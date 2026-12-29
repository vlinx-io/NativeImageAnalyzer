package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode as B

/** A public constructor can survive as default initialization followed by one
 * private helper. Rejoin it only with exact bytecode, native argument and
 * private-allocation evidence; an inline frame alone is not a replacement. */
internal object PlatformConstructorDelegation {
    sealed interface Input {
        data class Argument(val index: Int) : Input
        data class Constant(val value: Int) : Input
    }
    data class Proof(val descriptor: String, val callOffset: Int, val inputs: List<Input>)

    fun prove(owner: String, constructor: B.Method, default: B.Method,
              terminal: CoreSignature, resolves: (B.Member) -> Boolean): Proof? {
        if (constructor.name != "<init>" || constructor.access and 1 == 0 ||
            constructor.access and (8 or 32 or 256 or 1024) != 0 || constructor.hasExceptionHandlers ||
            default.name != "<init>" || default.descriptor != "()V" || default.hasExceptionHandlers ||
            terminal.isStatic || terminal.isPublic || terminal.returnType != "void") return null
        val public = Signatures.fromDescriptor(owner, "<init>", constructor.descriptor, false, true)
        if (public.returnType != "void" || public.params.isEmpty() || public.params.any { it in ProgramFacts.PRIMITIVE }) return null
        val prefix = default.instructions.dropLast(1)
        if (default.instructions.lastOrNull()?.opcode != 177 || prefix.isEmpty()) return null
        fun same(a: B.Instruction, b: B.Instruction) = a.opcode == b.opcode && a.member == b.member &&
            a.literal == b.literal && a.intConstant == b.intConstant && a.floatBits == b.floatBits &&
            a.local == b.local && a.branchTarget == b.branchTarget
        if (constructor.instructions.size <= prefix.size ||
            !prefix.zip(constructor.instructions).all { (a, b) -> same(a, b) }) return null
        val tail = constructor.instructions.drop(prefix.size)
        if (tail.size != terminal.params.size + 3 || tail.first().opcode != 42 ||
            tail.last().opcode != 177 || tail[tail.lastIndex - 1].opcode != 182) return null
        val call = tail[tail.lastIndex - 1]
        if (call.member?.let { it.name == terminal.name && it.descriptor == terminal.descriptor && resolves(it) } != true) return null
        val inputs = tail.subList(1, tail.size - 2).zip(terminal.params).map { (load, type) ->
            if (load.opcode == 25 || load.opcode in 43..45) {
                val index = (load.local ?: return null) - 1
                if (public.params.getOrNull(index) != type) return null
                Input.Argument(index)
            } else {
                val value = load.intConstant ?: return null
                if (type !in setOf("int", "boolean") || type == "boolean" && value !in 0..1) return null
                Input.Constant(value)
            }
        }
        if (inputs.filterIsInstance<Input.Argument>().map { it.index }.toSet() != public.params.indices.toSet()) return null
        return Proof(constructor.descriptor, call.offset, inputs)
    }

    fun recover(proof: Proof, count: Int, actual: List<Expr>, constant: (Expr) -> Long?): List<Expr>? {
        if (actual.size != proof.inputs.size) return null
        val result = arrayOfNulls<Expr>(count)
        for ((input, value) in proof.inputs.zip(actual)) when (input) {
            is Input.Argument -> {
                if (input.index !in result.indices) return null
                val previous = result[input.index]
                if (previous != null && !ObjectIdentity.same(previous, value)) return null
                result[input.index] = value
            }
            is Input.Constant -> if (constant(value) != input.value.toLong()) return null
        }
        return result.map { it ?: return null }
    }

    /** The helper must be the first observable operation after allocation.
     * Moving Java's allocation to its constructor call cannot cross an escape,
     * observation, different handler, branch or another allocation. */
    fun prefix(function: SsaFunction, allocation: CallSite, terminal: CallSite,
               recipe: PlatformDefaultInitialization.Recipe,
               constant: (Expr, Int) -> ByteArray?, immutableLoad: (Expr) -> Boolean = { false }): List<Stmt.Store>? {
        if (function.unsupported.isNotEmpty() || allocation.handlers != terminal.handlers) return null
        var block = function.blocks.values.singleOrNull { b -> b.stmts.any { it is Stmt.Call && it.site === allocation } } ?: return null
        var index = block.stmts.indexOfFirst { it is Stmt.Call && it.site === allocation } + 1
        val seen = hashSetOf(block.start)
        val addressProof = MonitorLayout.Proof(function.abi.intArg(0))
        val stores = arrayListOf<Stmt.Store>()
        val writes = arrayListOf<Pair<Int, ByteArray>>()
        while (true) {
            while (index < block.stmts.size) when (val statement = block.stmts[index++]) {
                is Stmt.Assign -> if (statement.value.def?.let {
                    ConstructorDelegation.observable(it) && !immutableLoad(it)
                } == true) return null
                is Stmt.Store -> {
                    val (base, offset) = addressProof.address(statement.target) ?: return null
                    if ((base as? Expr.CallResult)?.let { it.call === allocation && TargetAbi.isIntReturn(it.loc) } != true ||
                        offset !in 4..4096) return null
                    val bytes = constant(statement.value, statement.width)?.takeIf { it.size == statement.width } ?: return null
                    stores.add(statement); writes.add(offset.toInt() to bytes)
                }
                is Stmt.Call -> return stores.takeIf { statement.site === terminal && PlatformDefaultInitialization.matches(recipe, writes) }
                else -> return null
            }
            val next = block.succ.singleOrNull()?.let { function.blocks[it] } ?: return null
            if (next.pred != setOf(block.start) || !seen.add(next.start)) return null
            block = next; index = 0
        }
    }

    data class Match(val call: CorePipeline.ResolvedCall, val stores: List<Stmt.Store>)
    fun resolve(binary: BinaryFile, function: SsaFunction, site: CallSite, sig: CoreSignature, args: List<Expr>,
                allocatedType: (CallSite) -> String?, constant: (Expr) -> Long?,
                bytes: (Expr, Int) -> ByteArray?): Match? {
        if (sig.isStatic || sig.isPublic || sig.returnType != "void" || args.size != sig.params.size + 1) return null
        val receiver = ExpressionRoots().resolve(args.first()) as? Expr.CallResult ?: return null
        if (!TargetAbi.isIntReturn(receiver.loc)) return null
        val owner = allocatedType(receiver.call) ?: return null
        val hubs = Hubs.of(binary)
        if (!hubs.isPlatformClass(owner)) return null
        val home = PlatformJdk.homeFor(binary) ?: return null
        val methods = B.methodsFromJdk(owner, home) ?: return null
        val default = methods.singleOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: return null
        val recipe = PlatformDefaultInitialization.recipe(binary, owner) ?: return null
        val frames = binary.svmMapping().getInlineStack(site.address + function.abi.defaultCallInsnSize.toLong()) ?: return null
        val frame = frames.singleOrNull { it.className == owner && it.methodName == "<init>" } ?: return null
        fun resolves(member: B.Member): Boolean {
            if (member.owner !in hubs.superChain(owner)) return false
            for (type in hubs.superChain(member.owner)) {
                val declared = B.methodsFromJdk(type, home)?.filter { it.name == member.name && it.descriptor == member.descriptor } ?: return false
                if (declared.isNotEmpty()) return type == sig.owner && declared.size == 1 && declared.single().access and 16 != 0
            }
            return false
        }
        val proof = methods.filter { frame.sourceLineNumber in it.sourceLines }.mapNotNull {
            prove(owner, it, default, sig, ::resolves)?.takeIf { p -> p.callOffset == frame.bci }
        }.singleOrNull() ?: return null
        val constructor = Signatures.fromDescriptor(owner, "<init>", proof.descriptor, false, true)
        val recovered = recover(proof, constructor.params.size, args.drop(1), constant) ?: return null
        fun immutableLoad(expression: Expr): Boolean {
            val load = ExpressionRoots().resolve(expression) as? Expr.Load
            val address = load?.address?.let { ExpressionRoots().resolve(it) } as? Expr.Const
            return load != null && address != null && binary.isReadOnlyMemory(address.value, load.width)
        }
        val stores = prefix(function, receiver.call, site, recipe, { value, width ->
            // A vector loaded before the private window still needs immutable
            // image storage; observing its current bytes is not a constant proof.
            val root = ExpressionRoots().resolve(value)
            if (width > 8 && root !is Expr.Const && !immutableLoad(root)) null else bytes(value, width)
        }, ::immutableLoad) ?: return null
        return Match(CorePipeline.ResolvedCall(constructor, listOf(args.first()) + recovered, site, null), stores)
    }
}
