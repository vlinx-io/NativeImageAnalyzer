package io.vlinx.image.analyzer.core

/**
 * 控制流结构化(L4)。
 *
 * 算法取自 Norman Ramsey, "Beyond Relooper: Recursive Translation of Unstructured
 * Control Flow to Structured Control Flow" (ICFP 2022)：沿支配树递归，
 * 循环头生成带标签的循环，汇合点(有两条以上前向入边的结点)生成带标签的块，
 * 跳转翻译成 continue(回边)、break(到汇合点)或直接内联(只有一条入边的后继)。
 * 对任何可归约的控制流图都成立，不需要猜测 while/if 的形状；美化另做。
 * 不可归约的图(回边目标不支配回边起点)直接报错，由调用方退回旧流水线。
 */
class Structurer(
    private val entry: Long,
    private val succ: Map<Long, List<Long>>,
    private val emitter: Emitter,
) {
    sealed interface Term {
        data class Goto(val target: Long) : Term
        data class Cond(val cond: String, val taken: Long, val fallthrough: Long) : Term
        data class Exit(val stmts: List<JStmt>) : Term
    }

    interface Emitter {
        fun body(node: Long): List<JStmt>
        fun terminator(node: Long): Term
        /** 走 from→to 这条边之前要做的复制(phi 的赋值) */
        fun edge(from: Long, to: Long): List<JStmt>
    }

    class Irreducible(message: String) : Exception(message)

    private val rpo = ArrayList<Long>()
    private val rpoIndex = HashMap<Long, Int>()
    private val preds = HashMap<Long, MutableList<Long>>()
    private val idom = HashMap<Long, Long>()
    private val children = HashMap<Long, MutableList<Long>>()

    private sealed interface Ctx {
        data class LoopHeadedBy(val node: Long) : Ctx
        data class BlockFollowedBy(val node: Long) : Ctx
        data object IfThenElse : Ctx
    }

    fun run(): List<JStmt> {
        computeOrder(); computeDominators()
        for ((n, ss) in succ) for (s in ss) if (s in rpoIndex && n in rpoIndex) {
            if (rpoIndex.getValue(s) <= rpoIndex.getValue(n) && !dominates(s, n))
                throw Irreducible("edge 0x${n.toString(16)} -> 0x${s.toString(16)}")
        }
        return doTree(entry, emptyList())
    }

    private fun label(n: Long) = "L" + n.toString(16)
    private fun loopLabel(n: Long) = "loop" + n.toString(16)

    private fun isLoopHeader(n: Long) = preds[n].orEmpty().any { rpoIndex.getValue(it) >= rpoIndex.getValue(n) }
    private fun forwardPreds(n: Long) = preds[n].orEmpty().filter { rpoIndex.getValue(it) < rpoIndex.getValue(n) }
    private fun isMerge(n: Long) = forwardPreds(n).size >= 2

    private fun doTree(x: Long, ctx: List<Ctx>): List<JStmt> {
        val merges = children[x].orEmpty().filter(::isMerge).sortedByDescending { rpoIndex.getValue(it) }
        return if (isLoopHeader(x)) listOf(JStmt.Loop(loopLabel(x), nodeWithin(x, merges, listOf(Ctx.LoopHeadedBy(x)) + ctx)))
            else nodeWithin(x, merges, ctx)
    }

    private fun nodeWithin(x: Long, merges: List<Long>, ctx: List<Ctx>): List<JStmt> {
        if (merges.isNotEmpty()) {
            val y = merges.first()
            val inner = nodeWithin(x, merges.drop(1), listOf(Ctx.BlockFollowedBy(y)) + ctx)
            return listOf(JStmt.Block(label(y), inner)) + doTree(y, ctx)
        }
        val out = ArrayList(emitter.body(x))
        when (val t = emitter.terminator(x)) {
            is Term.Exit -> out.addAll(t.stmts)
            is Term.Goto -> out.addAll(doBranch(x, t.target, ctx))
            is Term.Cond -> {
                val inner = listOf(Ctx.IfThenElse) + ctx
                out.add(JStmt.If(t.cond, doBranch(x, t.taken, inner), doBranch(x, t.fallthrough, inner)))
            }
        }
        return out
    }

    private fun doBranch(x: Long, y: Long, ctx: List<Ctx>): List<JStmt> {
        val copies = emitter.edge(x, y)
        return when {
            rpoIndex.getValue(y) <= rpoIndex.getValue(x) -> {
                require(ctx.any { it == Ctx.LoopHeadedBy(y) }) { "continue target 0x${y.toString(16)} not an enclosing loop" }
                copies + JStmt.Continue(loopLabel(y))
            }
            isMerge(y) -> {
                require(ctx.any { it == Ctx.BlockFollowedBy(y) }) { "break target 0x${y.toString(16)} not an enclosing block" }
                copies + JStmt.Break(label(y))
            }
            else -> copies + doTree(y, ctx)
        }
    }

    private fun computeOrder() {
        val seen = HashSet<Long>(); val post = ArrayList<Long>()
        val stack = ArrayDeque<Pair<Long, Iterator<Long>>>()
        seen.add(entry); stack.addLast(entry to succ[entry].orEmpty().iterator())
        while (stack.isNotEmpty()) {
            val (n, it) = stack.last()
            if (it.hasNext()) { val m = it.next(); if (seen.add(m)) stack.addLast(m to succ[m].orEmpty().iterator()) }
            else { post.add(n); stack.removeLast() }
        }
        rpo.addAll(post.asReversed())
        rpo.forEachIndexed { i, n -> rpoIndex[n] = i }
        for (n in rpo) for (s in succ[n].orEmpty()) if (s in rpoIndex) preds.getOrPut(s) { ArrayList() }.add(n)
    }

    private fun computeDominators() {
        idom[entry] = entry
        var changed = true
        while (changed) {
            changed = false
            for (b in rpo) {
                if (b == entry) continue
                val ps = preds[b].orEmpty().filter { it in idom }
                if (ps.isEmpty()) continue
                var d = ps.first()
                for (p in ps.drop(1)) d = intersect(p, d)
                if (idom[b] != d) { idom[b] = d; changed = true }
            }
        }
        for ((b, d) in idom) if (b != entry) children.getOrPut(d) { ArrayList() }.add(b)
    }

    private fun intersect(a0: Long, b0: Long): Long {
        var a = a0; var b = b0
        while (a != b) {
            while (rpoIndex.getValue(a) > rpoIndex.getValue(b)) a = idom.getValue(a)
            while (rpoIndex.getValue(b) > rpoIndex.getValue(a)) b = idom.getValue(b)
        }
        return a
    }

    private fun dominates(a: Long, b0: Long): Boolean {
        var b = b0
        while (true) { if (b == a) return true; val d = idom.getValue(b); if (d == b) return false; b = d }
    }
}
