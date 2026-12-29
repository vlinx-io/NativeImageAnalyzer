package io.vlinx.image.analyzer.core

import java.util.IdentityHashMap

/** Prove k * heapBase + offset by monotone propagation over the SSA graph. */
internal object HeapAffineValues {
    // Null state is bottom (no anchored value yet). Unknown is top (conflicting
    // or non-affine evidence). Each node changes at most twice, including SCCs.
    private sealed interface State {
        data class Affine(val heap: Long, val offset: Long) : State
        data object Unknown : State
    }
    private class Node(val expr: Expr) {
        val inputs = ArrayList<Node>()
        val users = ArrayList<Node>()
        var state: State? = null
        var queued = false
    }
    private fun key(e: Expr): Any = if (e is Expr.Use) e.value else e
    private fun join(a: State?, b: State?): State? = when {
        a == null -> b
        b == null || a == b -> a
        else -> State.Unknown
    }

    fun of(expr: Expr?): Pair<Long, Long>? {
        if (expr == null) return null
        val nodes = IdentityHashMap<Any, Node>()
        val pending = ArrayDeque<Node>()
        fun node(e: Expr): Node = nodes[key(e)] ?: Node(e).also { nodes[key(e)] = it; pending.add(it) }
        val root = node(expr)
        while (pending.isNotEmpty()) {
            val n = pending.removeFirst()
            val children = when (val e = n.expr) {
                is Expr.Use -> e.value.def?.let(::listOf) ?: e.value.phiInputs?.values?.toList().orEmpty()
                is Expr.Ext -> listOf(e.a)
                is Expr.Trunc -> listOf(e.a)
                is Expr.Binary -> if (e.op in setOf(BinOp.ADD, BinOp.SUB, BinOp.SHL, BinOp.MUL, BinOp.AND, BinOp.OR, BinOp.XOR, BinOp.SHR, BinOp.SAR)) listOf(e.a, e.b) else emptyList()
                else -> emptyList()
            }
            for (child in children) { val input = node(child); n.inputs.add(input); input.users.add(n) }
        }
        fun evaluate(n: Node): State? = when (val e = n.expr) {
            is Expr.Const -> State.Affine(0, e.value)
            is Expr.Entry -> if (TargetAbi.isHeapBase(e.loc)) State.Affine(1, 0) else State.Unknown
            is Expr.Use -> if (n.inputs.isEmpty()) State.Unknown else n.inputs.fold(null as State?) { s, input -> join(s, input.state) }
            is Expr.Ext, is Expr.Trunc -> when (val s = n.inputs.single().state) {
                null -> null
                State.Unknown -> State.Unknown
                is State.Affine -> if (s.heap != 0L) State.Unknown else State.Affine(0, when (e) {
                    is Expr.Ext -> if (e.signed) s.offset else SsaBuilder.unsigned(s.offset, e.a.width)
                    is Expr.Trunc -> SsaBuilder.truncate(s.offset, e.width)
                    else -> error("unreachable")
                })
            }
            is Expr.Binary -> if (n.inputs.size != 2) State.Unknown else {
                val a = n.inputs[0].state; val b = n.inputs[1].state
                when {
                    a === State.Unknown || b === State.Unknown -> State.Unknown
                    a == null || b == null -> null
                    a is State.Affine && b is State.Affine -> when (e.op) {
                        BinOp.ADD -> State.Affine(a.heap + b.heap, a.offset + b.offset)
                        BinOp.SUB -> State.Affine(a.heap - b.heap, a.offset - b.offset)
                        BinOp.SHL -> if (b.heap == 0L) State.Affine(a.heap shl b.offset.toInt(), a.offset shl b.offset.toInt()) else State.Unknown
                        BinOp.MUL -> if (b.heap == 0L) State.Affine(a.heap * b.offset, a.offset * b.offset)
                            else if (a.heap == 0L) State.Affine(b.heap * a.offset, b.offset * a.offset) else State.Unknown
                        BinOp.AND -> if (a.heap == 0L && b.heap == 0L) State.Affine(0, SsaBuilder.truncate(a.offset and b.offset, e.width)) else State.Unknown
                        BinOp.OR -> if (a.heap == 0L && b.heap == 0L) State.Affine(0, SsaBuilder.truncate(a.offset or b.offset, e.width)) else State.Unknown
                        BinOp.XOR -> if (a.heap == 0L && b.heap == 0L) State.Affine(0, SsaBuilder.truncate(a.offset xor b.offset, e.width)) else State.Unknown
                        BinOp.SHR -> if (a.heap == 0L && b.heap == 0L) State.Affine(0, SsaBuilder.truncate(SsaBuilder.unsigned(a.offset, e.width) ushr (b.offset and if (e.width == 8) 63 else 31).toInt(), e.width)) else State.Unknown
                        BinOp.SAR -> if (a.heap == 0L && b.heap == 0L) State.Affine(0, SsaBuilder.truncate(SsaBuilder.truncate(a.offset, e.width) shr (b.offset and if (e.width == 8) 63 else 31).toInt(), e.width)) else State.Unknown
                        else -> State.Unknown
                    }
                    else -> State.Unknown
                }
            }
            else -> State.Unknown
        }
        val work = ArrayDeque<Node>()
        fun enqueue(n: Node) { if (!n.queued) { n.queued = true; work.add(n) } }
        nodes.values.forEach(::enqueue)
        while (work.isNotEmpty()) {
            val n = work.removeFirst(); n.queued = false
            val next = join(n.state, evaluate(n))
            if (next != n.state) { n.state = next; n.users.forEach(::enqueue) }
        }
        return (root.state as? State.Affine)?.let { it.heap to it.offset }
    }
}
