package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame

/** A null-receiver check keeps the caller's exact invocation BCI after inlining. */
internal object InlineReceivers {
    data class Proof(val block: Long, val receiver: Expr, val type: String)

    fun find(ssa: SsaFunction, binary: BinaryFile): List<Proof> {
        val abi = ssa.abi
        val callSize = abi.defaultCallInsnSize.toLong()
        val mapping = binary.svmMapping()
        val contexts by lazy { mapping.getAllInlineContextsForRange(ssa.entry, mapping.getNextMethodAddr(ssa.entry)).values }
        val npeName = "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNullPointerException"
        val out = ArrayList<Proof>()
        val calls = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
        for (block in ssa.blocks.values) {
            val branch = block.stmts.lastOrNull() as? Stmt.Branch ?: continue
            for (edge in listOf(branch.taken, branch.fallthrough)) {
                val target = ssa.blocks[edge] ?: continue
                if (target.pred.size != 1 || target.pred.single() != block.start) continue
                val call = target.stmts.filterIsInstance<Stmt.Call>().singleOrNull() ?: continue
                if (call.site.target?.let(mapping::getMethodName) != npeName || target.stmts.any {
                        it !is Stmt.Assign && it !is Stmt.Call && it !is Stmt.Terminate
                    }) continue
                val invocation = mapping.getInlineStack(call.address + callSize) ?: continue
                val receiverType = owner(invocation, contexts) { owner, name ->
                    if (!Signatures.isUserClass(binary, owner)) null else
                        mapping.methodsOf(owner, name)
                            .singleOrNull()?.let { Signatures.at(binary, it.address) }
                } ?: continue
                // Other implementations at this BCI may remain outlined.
                val otherTargets = calls.filter {
                    mapping.getInlineStack(it.address + callSize)?.let { frames -> sameInvocation(frames, invocation) } == true &&
                        it.site.target?.let(mapping::getMethodName) != npeName
                }
                if (otherTargets.any { c -> c.site.target?.let { Signatures.at(binary, it) }?.let {
                        !it.isStatic && it.owner == receiverType && it.params.isEmpty()
                    } != true }) continue
                var value = nullValue(branch, edge) ?: continue
                val roots = ExpressionRoots()
                while (true) {
                    value = roots.resolve(value)
                    value = when {
                        value is Expr.Ext && !value.signed && value.a.width >= 4 -> value.a
                        value is Expr.Trunc && value.width >= 4 -> value.a
                        else -> break
                    }
                }
                if (value !is Expr.Load || value.width != 4) continue
                val decoded = Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8),
                    Expr.Binary(BinOp.MUL, Expr.Ext(value, false, 8), Expr.Const(8, 8), 8), 8)
                out.add(Proof(block.start, decoded, receiverType))
            }
        }
        return out
    }

    // ResolvedInlineFrame.equals deliberately ignores BCI for other clients.
    // Invocation matching must compare it explicitly.
    fun sameInvocation(a: List<ResolvedInlineFrame>, b: List<ResolvedInlineFrame>): Boolean =
        a.size == b.size && a.indices.all { i ->
            a[i].className == b[i].className && a[i].methodName == b[i].methodName &&
                a[i].bci >= 0 && a[i].bci == b[i].bci
        }

    fun owner(invocation: List<ResolvedInlineFrame>, contexts: Collection<List<ResolvedInlineFrame>>,
              signature: (String, String) -> CoreSignature?): String? {
        if (invocation.isEmpty() || invocation.any { it.bci < 0 }) return null
        val callees = contexts.mapNotNull { stack ->
            if (stack.size <= invocation.size || !sameInvocation(stack.takeLast(invocation.size), invocation)) null
            else stack[stack.size - invocation.size - 1].let { it.className to it.methodName }
        }.toSet()
        val (owner, method) = callees.singleOrNull() ?: return null
        val sig = signature(owner, method) ?: return null
        // With no Java arguments, an invocation's NPE guard tests its receiver.
        // Static calls and constructor/null-argument checks supply no such proof.
        return owner.takeIf { !sig.isStatic && sig.params.isEmpty() && method != "<init>" }
    }

    /** Only an explicit full compressed-word comparison with zero is evidence. */
    fun nullValue(branch: Stmt.Branch, nullSuccessor: Long): Expr? {
        val roots = ExpressionRoots()
        val condition = roots.resolve(branch.cond) as? Expr.Cond ?: return null
        if (condition.cc !in setOf(Cc.E, Cc.NE)) return null
        val zeroEdge = if (condition.cc == Cc.E) branch.taken else branch.fallthrough
        if (zeroEdge != nullSuccessor) return null
        val flags = roots.resolve(condition.flags) as? Expr.Flags ?: return null
        if (flags.operandWidth != 4) return null
        val a = roots.resolve(flags.a); val b = roots.resolve(flags.b)
        return when (flags.kind) {
            FlagKind.TEST -> a.takeIf { ObjectIdentity.same(a, b) }
            FlagKind.CMP -> when {
                ConstantCopies.resolve(b)?.value == 0L -> a
                ConstantCopies.resolve(a)?.value == 0L -> b
                else -> null
            }
            else -> null
        }
    }
}
