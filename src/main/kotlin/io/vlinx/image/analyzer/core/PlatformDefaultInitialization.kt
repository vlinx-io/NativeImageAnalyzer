package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization

/** A no-argument platform constructor may replace native initialization only
 * when its complete superclass chain consists of constant writes to this.
 * Nonzero fields additionally need independent native layout evidence. */
internal object PlatformDefaultInitialization {
    data class FieldValue(val field: PlatformBytecode.Member, val bits: Long, val width: Int)
    data class Recipe(val size: Int, val fields: Map<Int, ByteArray>)

    fun constants(owner: String, parent: (String) -> String?,
                  methods: (String) -> List<PlatformBytecode.Method>?): List<FieldValue>? {
        val seen = hashSetOf<String>()
        fun visit(name: String): List<FieldValue>? {
            if (!seen.add(name) || seen.size > 64) return null
            val method = methods(name)?.singleOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: return null
            if (method.hasExceptionHandlers || method.access and (8 or 256 or 1024) != 0) return null
            val code = method.instructions
            if (name == "java.lang.Object") return emptyList<FieldValue>().takeIf { code.map { it.opcode } == listOf(177) }
            if (code.size < 3 || code[0].opcode != 42 || code[1].opcode != 183 || code.last().opcode != 177) return null
            val superName = parent(name) ?: return null
            if (code[1].member != PlatformBytecode.Member(superName, "<init>", "()V")) return null
            val values = visit(superName)?.toMutableList() ?: return null
            var index = 2
            while (index < code.lastIndex) {
                if (index + 2 >= code.lastIndex || code[index].opcode != 42 || code[index + 2].opcode != 181) return null
                val field = code[index + 2].member ?: return null
                if (field.owner != name || values.any { it.field == field }) return null
                val constant = code[index + 1]
                val value = when (field.descriptor) {
                    "F" -> constant.floatBits?.let { FieldValue(field, it.toLong() and 0xffffffffL, 4) }
                    "I", "S", "B", "C", "Z" -> constant.intConstant?.let {
                        val width = when (field.descriptor) { "B", "Z" -> 1; "S", "C" -> 2; else -> 4 }
                        FieldValue(field, it.toLong() and ((1L shl (width * 8)) - 1), width)
                    }
                    else -> if ((field.descriptor.startsWith("L") || field.descriptor.startsWith("[")) && constant.opcode == 1)
                        FieldValue(field, 0, 4) else null
                } ?: return null
                values.add(value); index += 3
            }
            return values
        }
        return visit(owner)
    }

    /** A unique direct floating argument assignment in the bytecode and a
     * unique unchanged native argument store to this bind the field slot.
     * Floating fields avoid ambiguous integer narrowing/reference encoding. */
    fun floatingParameter(method: PlatformBytecode.Method, field: PlatformBytecode.Member,
                          signature: CoreSignature, abi: TargetAbi = TargetAbi.LINUX_AMD64): Loc? {
        if (field.descriptor != "F" || method.name != "<init>" || signature.name != "<init>" ||
            signature.isStatic || method.descriptor != signature.descriptor || method.access and 8 != 0) return null
        // Keep this private to its direct field assignments. In particular a
        // bitcast of the float into a different integer field is not layout
        // evidence for an optimized-away floating field.
        val code = method.instructions
        val parameterTypes = hashMapOf<Int, String>()
        var slot = 1
        for (type in signature.params) { parameterTypes[slot] = type; slot += if (type in setOf("long", "double")) 2 else 1 }
        val assigned = hashSetOf<Int>()
        for ((at, instruction) in code.withIndex()) {
            if (instruction.opcode in 54..78 || instruction.opcode == 132 || instruction.opcode == 196) {
                // Capacity clamping is allowed, but no parameter may be
                // reassigned from another parameter or a computed value.
                if (instruction.opcode != 54 && instruction.opcode !in 59..62 || instruction.local == 0 ||
                    parameterTypes[instruction.local] != "int" || at == 0 || code[at - 1].intConstant == null) return null
            }
            if (instruction.local != 0 || instruction.opcode != 25 && instruction.opcode !in 42..45) continue
            if (at == 0 && code.getOrNull(1)?.let { it.opcode == 183 && it.member?.name == "<init>" && it.member.descriptor == "()V" } == true) continue
            val load = code.getOrNull(at + 1) ?: return null
            var end = at + 2
            if (load.opcode == 21 || load.opcode in 26..29) {
                if (parameterTypes[load.local] != "int") return null
                if (code.getOrNull(end)?.opcode == 184) {
                    if (code[end].member?.descriptor != "(I)I") return null
                    end++
                }
                if (code.getOrNull(end)?.member?.descriptor != "I") return null
            } else if (load.opcode != 23 && load.opcode !in 34..37) return null
            if (code.getOrNull(end)?.opcode != 181 || !assigned.add(end)) return null
        }
        if (code.indices.filter { code[it].opcode == 181 }.toSet() != assigned) return null
        val writes = method.instructions.withIndex().filter { it.value.opcode == 181 && it.value.member?.descriptor == "F" }
        val write = writes.singleOrNull()?.takeIf { it.value.member == field && it.index >= 2 } ?: return null
        val receiver = method.instructions[write.index - 2]
        val argument = method.instructions[write.index - 1]
        if (receiver.opcode != 42 || argument.opcode != 23 && argument.opcode !in 34..37) return null
        var local = 1
        val index = signature.params.indices.singleOrNull { i ->
            val current = local; local += if (signature.params[i] in setOf("long", "double")) 2 else 1
            current == argument.local && signature.params[i] == "float"
        } ?: return null
        return signature.locations(abi).getOrNull(index + 1)?.first
    }

    fun floatingSlot(function: SsaFunction, location: Loc, abi: TargetAbi = function.abi): Int? {
        if (function.unsupported.isNotEmpty()) return null
        val arg0 = abi.intArg(0)
        val proof = MonitorLayout.Proof(arg0)
        val matches = function.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Store>().mapNotNull { store ->
            if (store.width != 4) return@mapNotNull null
            val value = proof.low(store.value, 4)
            if (value !is Expr.Entry || value.loc != location || value.width < 4) return@mapNotNull null
            val address = proof.address(store.target) ?: return@mapNotNull null
            if (address.first != Expr.Entry(arg0, 8) || address.second !in 4..4096 || address.second % 4 != 0L)
                return@mapNotNull null
            address.second.toInt()
        }
        return matches.singleOrNull()
    }

    private val cache = java.util.WeakHashMap<BinaryFile, MutableMap<String, Recipe?>>()
    fun recipe(binary: BinaryFile, owner: String): Recipe? = synchronized(cache) {
        val records = cache.getOrPut(binary) { hashMapOf() }
        if (records.containsKey(owner)) return records[owner]
        val result = discover(binary, owner)
        records[owner] = result
        result
    }

    private fun discover(binary: BinaryFile, owner: String): Recipe? {
        val home = PlatformJdk.homeFor(binary) ?: return null
        val hubs = Hubs.of(binary)
        if (!hubs.isPlatformClass(owner)) return null
        fun methods(name: String) = PlatformBytecode.methodsFromJdk(name, home)
        val constructor = methods(owner)?.singleOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: return null
        if (constructor.access and 1 == 0) return null
        val values = constants(owner, { hubs.hub(it)?.superName }, ::methods) ?: return null
        val size = hubs.instanceSize(owner)?.takeIf { it in 8..4096 } ?: return null
        val fields = linkedMapOf<Int, ByteArray>()
        for (value in values.filter { it.bits != 0L }) {
            if (value.field.descriptor != "F") return null
            val candidates = binary.svmMapping().getMappedMethods().values.filter {
                it.className == value.field.owner && it.methodName == "<init>"
            }.mapNotNull { mapped ->
                val signature = Signatures.at(binary, mapped.address) ?: return@mapNotNull null
                if (signature.owner != value.field.owner || signature.isStatic) return@mapNotNull null
                val code = methods(value.field.owner)?.singleOrNull { it.name == "<init>" && it.descriptor == signature.descriptor }
                    ?: return@mapNotNull null
                val parent = hubs.hub(value.field.owner)?.superName ?: return@mapNotNull null
                if (code.instructions.getOrNull(1)?.member != PlatformBytecode.Member(parent, "<init>", "()V") ||
                    constants(parent, { hubs.hub(it)?.superName }, ::methods) == null) return@mapNotNull null
                val abi = TargetAbi.of(binary)
                val parameter = floatingParameter(code, value.field, signature, abi) ?: return@mapNotNull null
                val flow = NativeStaticInitialization.graph(binary, mapped.address) ?: return@mapNotNull null
                val function = try { SsaBuilder(flow, abi).build() } catch (_: Exception) { return@mapNotNull null }
                floatingSlot(function, parameter, abi)
            }.distinct()
            val slot = candidates.singleOrNull() ?: return null
            if (slot + value.width > size || fields.any { (offset, data) -> slot < offset + data.size && offset < slot + value.width }) return null
            fields[slot] = ByteArray(value.width) { (value.bits ushr (it * 8)).toByte() }
        }
        return Recipe(size, fields)
    }

    /** Every observed byte must match the JVM default plus the proved field
     * constants, and every nonzero field must be completely covered. */
    fun matches(recipe: Recipe, writes: List<Pair<Int, ByteArray>>): Boolean {
        if (writes.isEmpty()) return false
        val actual = hashMapOf<Int, Byte>()
        for ((offset, data) in writes) {
            if (offset < 4 || data.isEmpty() || offset.toLong() + data.size > recipe.size) return false
            for ((index, byte) in data.withIndex()) if (actual.put(offset + index, byte) != null) return false
        }
        val expected = hashMapOf<Int, Byte>()
        for ((offset, data) in recipe.fields) for ((index, byte) in data.withIndex()) expected[offset + index] = byte
        return expected.keys.all { it in actual } && actual.all { (offset, byte) -> byte == (expected[offset] ?: 0.toByte()) }
    }

    /** Stop at the first escape, call or branch. A load of the fresh state
     * before completion invalidates the whole candidate, including dead loads. */
    fun stores(function: SsaFunction, site: CallSite, recipe: Recipe,
               constant: (Expr, Int) -> ByteArray?): List<Stmt.Store>? {
        var block = function.blocks.values.singleOrNull { b -> b.stmts.any { it is Stmt.Call && it.site === site } } ?: return null
        var index = block.stmts.indexOfFirst { it is Stmt.Call && it.site === site } + 1
        val proof = MonitorLayout.Proof(function.abi.intArg(0))
        fun offset(address: Expr): Long? {
            val (base, value) = proof.address(address) ?: return null
            val result = base as? Expr.CallResult ?: return null
            return value.takeIf { result.call === site && TargetAbi.isIntReturn(result.loc) }
        }
        val stores = arrayListOf<Stmt.Store>()
        val writes = arrayListOf<Pair<Int, ByteArray>>()
        val seen = hashSetOf(block.start)
        scan@ while (true) {
            while (index < block.stmts.size) {
                when (val statement = block.stmts[index++]) {
                    is Stmt.Assign -> {
                        var observation = false
                        statement.value.def?.let { expression -> SsaBuilder.rewrite(expression) { node ->
                            if (node is Expr.Load && offset(node.address) != null) observation = true
                            null
                        } }
                        if (observation) return null
                    }
                    is Stmt.Store -> {
                        val at = offset(statement.target) ?: break@scan
                        if (at !in 4..4096) return null
                        val bytes = constant(statement.value, statement.width)?.takeIf { it.size == statement.width } ?: return null
                        stores.add(statement); writes.add(at.toInt() to bytes)
                    }
                    else -> break@scan
                }
            }
            val exceptions = block.stmts.filterIsInstance<Stmt.Call>().flatMap { it.site.handlers }.toSet()
            val next = (block.succ - exceptions).singleOrNull()?.let { function.blocks[it] } ?: break
            if (next.pred != setOf(block.start) || !seen.add(next.start)) break
            block = next; index = 0
        }
        return stores.takeIf { matches(recipe, writes) }
    }
}
