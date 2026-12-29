package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization

/** Bind SVM's initializer flag through the serialization runtime's actual
 * conditional <clinit> record. Neither the presence of a mapped <clinit> nor
 * an initialized image object, by itself, proves this flag's meaning. */
internal object InitializerFlagReader {
    private const val OWNER = "java.io.ObjectStreamClass"
    private const val OUTPUT = "java.io.DataOutputStream"
    private const val METHOD = "computeDefaultSUID"
    private val predicate = PlatformBytecode.Member(OWNER, "hasStaticInitializer", "(Ljava/lang/Class;)Z")
    private val utf = PlatformBytecode.Member(OUTPUT, "writeUTF", "(Ljava/lang/String;)V")
    private val integer = PlatformBytecode.Member(OUTPUT, "writeInt", "(I)V")
    private const val UTF_HELPER = "(Ljava/lang/String;Ljava/io/DataOutput;)I"

    /** Exact bytecode slice: if (hasStaticInitializer(class)) write the JVM
     * initializer name, static modifier and void/no-argument descriptor. */
    fun markerCalls(method: PlatformBytecode.Method): List<Int>? {
        if (method.name != METHOD || method.descriptor != "(Ljava/lang/Class;)J" || method.access and 8 == 0) return null
        val code = method.instructions
        val start = code.indices.filter { code[it].opcode == 184 && code[it].member == predicate }.singleOrNull() ?: return null
        if (start < 1 || start + 11 >= code.size) return null
        val slice = code.subList(start - 1, start + 12)
        fun aload(i: Int) = slice[i].opcode == 25 || slice[i].opcode in 42..45
        if (!aload(0) || slice[0].local != 0 || slice[2].opcode != 153 ||
            slice[2].branchTarget != slice[12].offset ||
            !aload(3) || !aload(6) || !aload(9) || slice[3].local == null ||
            slice[3].local != slice[6].local || slice[3].local != slice[9].local ||
            slice[4].opcode !in 18..19 || slice[4].literal != "<clinit>" ||
            slice[5].opcode != 182 || slice[5].member != utf ||
            slice[7].intConstant != 8 || slice[7].opcode !in 2..17 ||
            slice[8].opcode != 182 || slice[8].member != integer ||
            slice[10].opcode !in 18..19 || slice[10].literal != "()V" ||
            slice[11].opcode != 182 || slice[11].member != utf) return null
        return listOf(slice[5].offset, slice[8].offset, slice[11].offset)
    }

    /** The positive native edge must contain the complete marker and rejoin
     * the zero edge. Only a byte loaded through the proved info field of the
     * unchanged Class argument can supply the predicate. */
    fun flagOffset(function: SsaFunction, infoSlot: Int, infoSize: Int,
                   companionSlot: Int = -1,
                   abi: TargetAbi = function.abi,
                   marker: (List<CallSite>) -> Boolean): Int? {
        val arg0 = abi.intArg(0)
        val proof = MonitorLayout.Proof(arg0)
        val candidates = function.blocks.values.mapNotNull { block ->
            val branch = block.stmts.lastOrNull() as? Stmt.Branch ?: return@mapNotNull null
            val cond = proof.root(branch.cond) as? Expr.Cond ?: return@mapNotNull null
            if (cond.cc !in setOf(Cc.E, Cc.NE) || branch.taken == branch.fallthrough) return@mapNotNull null
            val flags = proof.root(cond.flags) as? Expr.Flags ?: return@mapNotNull null
            if (flags.kind != FlagKind.CMP || flags.operandWidth != 1 ||
                (proof.root(flags.b) as? Expr.Const)?.value != 0L) return@mapNotNull null
            val load = proof.root(flags.a) as? Expr.Load ?: return@mapNotNull null
            if (load.width != 1) return@mapNotNull null
            val (info, field) = proof.address(load.address) ?: return@mapNotNull null
            if (field !in 4 until infoSize.toLong()) return@mapNotNull null
            val source = proof.decodedSlot(info)?.let(proof::address) ?: return@mapNotNull null
            val matchesSource = if (companionSlot > 0) {
                source.second == infoSlot.toLong() &&
                    proof.decodedSlot(source.first)?.let(proof::address) == (Expr.Entry(arg0, 8) to companionSlot.toLong())
            } else {
                source == (Expr.Entry(arg0, 8) to infoSlot.toLong())
            }
            if (!matchesSource) return@mapNotNull null
            val positive = if (cond.cc == Cc.NE) branch.taken else branch.fallthrough
            val negative = if (cond.cc == Cc.NE) branch.fallthrough else branch.taken
            val calls = arrayListOf<CallSite>()
            val seen = hashSetOf<Long>()
            var at = positive
            var previous = block.start
            while (at != negative) {
                if (!seen.add(at) || seen.size > 16) return@mapNotNull null
                val body = function.blocks[at] ?: return@mapNotNull null
                if (body.pred != setOf(previous) || body.stmts.any { it !is Stmt.Assign && it !is Stmt.Call }) return@mapNotNull null
                val current = body.stmts.filterIsInstance<Stmt.Call>().map { it.site }
                calls.addAll(current)
                if (calls.size > 3) return@mapNotNull null
                val next = (body.succ - current.flatMap { it.handlers }.toSet()).singleOrNull() ?: return@mapNotNull null
                previous = at
                at = next
            }
            if (calls.size != 3 || !marker(calls)) return@mapNotNull null
            field.toInt()
        }.distinct()
        return candidates.singleOrNull()
    }

    fun discover(binary: BinaryFile, infoSlot: Int, infoSize: Int, companionSlot: Int = -1): Int? {
        val home = PlatformJdk.homeFor(binary) ?: return null
        val bytecode = PlatformBytecode.methodsFromJdk(OWNER, home)?.singleOrNull {
            it.name == METHOD && it.descriptor == "(Ljava/lang/Class;)J"
        } ?: return null
        val bcis = markerCalls(bytecode) ?: return null
        val wrapper = PlatformBytecode.methodsFromJdk(OUTPUT, home)?.singleOrNull {
            it.name == "writeUTF" && it.descriptor == "(Ljava/lang/String;)V"
        } ?: return null
        val instructions = wrapper.instructions
        if (wrapper.hasExceptionHandlers || instructions.map { it.opcode } != listOf(43, 42, 184, 87, 177) ||
            instructions[2].member != PlatformBytecode.Member(OUTPUT, "writeUTF", UTF_HELPER)) return null
        val abi = TargetAbi.of(binary)
        val mapping = binary.svmMapping()
        val method = mapping.getMappedMethods().values.singleOrNull { it.qualifiedName == "$OWNER.$METHOD" } ?: return null
        val flow = NativeStaticInitialization.graph(binary, method.address) ?: return null
        val function = try { SsaBuilder(flow, abi).build() } catch (_: Exception) { return null }
        fun literal(expression: Expr): String? {
            val offset = HeapAffineValues.of(expression)?.takeIf { it.first == 1L && it.second > 0 }?.second ?: return null
            if (binary.heapObjectClassName(offset) != "java.lang.String") return null
            return (binary.getInstanceFromHeap(offset)?.value as? StringInstanceInfo)?.value
        }
        return flagOffset(function, infoSlot, infoSize, companionSlot, abi) { calls ->
            val arguments = arrayListOf<List<Expr>>()
            for ((index, site) in calls.withIndex()) {
                val signature = site.target?.let { Signatures.at(binary, it) } ?: return@flagOffset false
                if (signature.owner != OUTPUT || signature.name != (if (index == 1) "writeInt" else "writeUTF")) return@flagOffset false
                if (signature.descriptor != (if (index == 1) "(I)V" else UTF_HELPER) || signature.isStatic != (index != 1)) return@flagOffset false
                val frames = mapping.getInlineStack(flow.abi.callReturnIp(site, flow)).orEmpty()
                if (frames.singleOrNull { it.className == OWNER && it.methodName == METHOD }?.bci != bcis[index]) return@flagOffset false
                if (index != 1 && (frames.firstOrNull()?.let {
                        it.className == OUTPUT && it.methodName == "writeUTF" && it.bci == instructions[2].offset
                    } != true)) return@flagOffset false
                val args = signature.locations(flow.abi.defaultStackParamBase, flow.abi).map { (location, _) -> site.env[location] ?: return@flagOffset false }
                if (args.size != 2) return@flagOffset false
                arguments.add(args)
            }
            literal(arguments[0][0]) == "<clinit>" && literal(arguments[2][0]) == "()V" &&
                (ExpressionRoots().resolve(arguments[1][1]) as? Expr.Const)?.value == 8L &&
                ObjectIdentity.same(arguments[0][1], arguments[1][0]) && ObjectIdentity.same(arguments[0][1], arguments[2][1])
        }
    }
}
