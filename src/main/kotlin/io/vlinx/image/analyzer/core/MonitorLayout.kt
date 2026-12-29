package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Storage facts extracted from a complete runtime monitor-enter implementation.
 * These facts alone never authorize removing a lock operation. The caller must
 * separately prove the enter/exit control flow and the captured lock identity. */
internal data class MonitorLayout(val hubMonitorSlot: Long, val ownerSlot: Long,
                                  val countSlot: Long, val threadTokenSlot: Long) {
    companion object {
        fun fromEnter(flow: NativeValueFlow, function: SsaFunction, objectLocation: Loc): MonitorLayout? {
            if (function.unsupported.isNotEmpty()) return null
            val proof = Proof(objectLocation)
            val stores = function.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Store>()
            val found = stores.mapNotNull { store ->
                val op = flow.instructions[store.address]?.op
                if (store.width != 8 || (op != "lock cmpxchg" && op?.startsWith("cas") != true)) return@mapNotNull null
                val choice = proof.root(store.value) as? Expr.Select ?: return@mapNotNull null
                val test = proof.root(choice.cond) as? Expr.Cond ?: return@mapNotNull null
                val flags = proof.root(test.flags) as? Expr.Flags ?: return@mapNotNull null
                if (test.cc != Cc.E || flags.kind != FlagKind.CMP || flags.operandWidth != 8 ||
                    proof.root(flags.a) != Expr.Const(0, 8)) return@mapNotNull null
                val old = proof.root(flags.b) as? Expr.Load ?: return@mapNotNull null
                val unchanged = proof.root(choice.no) as? Expr.Load ?: return@mapNotNull null
                if (old.width != 8 || unchanged.width != 8 ||
                    proof.address(old.address) != proof.address(store.target) ||
                    proof.address(unchanged.address) != proof.address(store.target)) return@mapNotNull null
                val token = proof.root(choice.yes) as? Expr.Load ?: return@mapNotNull null
                val (thread, threadSlot) = proof.address(token.address) ?: return@mapNotNull null
                if (token.width != 8 || !TargetAbi.isThreadEntry(thread) || threadSlot < 0 || threadSlot % 8 != 0L)
                    return@mapNotNull null
                val (monitor, ownerSlot) = proof.address(store.target) ?: return@mapNotNull null
                val hubSlot = proof.monitorHubSlot(monitor) ?: return@mapNotNull null
                val counts = stores.mapNotNull { count ->
                    if (count.width != 4) return@mapNotNull null
                    val (base, slot) = proof.address(count.target) ?: return@mapNotNull null
                    if (base != monitor || slot < 4 || slot % 4 != 0L || slot < ownerSlot + 8 && ownerSlot < slot + 4)
                        return@mapNotNull null
                    val sum = proof.low(count.value, 4) as? Expr.Binary ?: return@mapNotNull null
                    if (sum.op != BinOp.ADD || sum.width != 4 || sum.a.width != 4 || sum.b.width != 4) return@mapNotNull null
                    val left = proof.low(sum.a, 4); val right = proof.low(sum.b, 4)
                    val load = when {
                        (right as? Expr.Const)?.value?.toInt() == 1 -> left as? Expr.Load
                        (left as? Expr.Const)?.value?.toInt() == 1 -> right as? Expr.Load
                        else -> null
                    } ?: return@mapNotNull null
                    if (load.width != 4 ||
                        proof.address(load.address) != proof.address(count.target)) return@mapNotNull null
                    slot
                }.distinct().singleOrNull() ?: return@mapNotNull null
                if (ownerSlot < 8 || ownerSlot % 8 != 0L) return@mapNotNull null
                MonitorLayout(hubSlot, ownerSlot, counts, threadSlot)
            }.distinct()
            return found.singleOrNull()
        }
    }

    internal class Proof(private val objectLocation: Loc) {
        private val roots = ExpressionRoots()
        fun root(e: Expr): Expr = roots.resolve(e)

        /** Only strip casts that preserve every bit of the requested low word. */
        fun low(value: Expr, width: Int): Expr {
            var e = root(value)
            repeat(32) {
                e = when (val x = e) {
                    is Expr.Ext -> if (x.a.width >= width) root(x.a) else return x
                    is Expr.Trunc -> if (x.width >= width) root(x.a) else return x
                    else -> return x
                }
            }
            return e
        }

        /** Flatten only full pointer additions; never identify separate loads. */
        fun address(value: Expr): Pair<Expr, Long>? {
            val terms = arrayListOf<Expr>(); var offset = 0L
            fun add(e: Expr): Boolean {
                val x = root(e)
                if (x.width != 8) return false
                return when (x) {
                    is Expr.Binary -> if (x.op == BinOp.ADD) add(x.a) && add(x.b) else { terms.add(x); true }
                    is Expr.Const -> { offset = try { Math.addExact(offset, x.value) } catch (_: ArithmeticException) { return false }; true }
                    else -> { terms.add(x); true }
                }
            }
            if (!add(value) || terms.isEmpty() || terms.size > 2) return null
            val base = if (terms.size == 1) terms.single() else {
                val heap = terms.singleOrNull { TargetAbi.isHeapBaseEntry(it) } ?: return null
                Expr.Binary(BinOp.ADD, heap, terms.single { it != heap }, 8)
            }
            return base to offset
        }

        fun decodedSlot(value: Expr): Expr? {
            val pointer = root(value) as? Expr.Binary ?: return null
            if (pointer.op != BinOp.ADD || pointer.width != 8 || !TargetAbi.isHeapBaseEntry(root(pointer.a))) return null
            val scaled = root(pointer.b) as? Expr.Binary ?: return null
            if (scaled.op != BinOp.MUL || scaled.width != 8 || root(scaled.b) != Expr.Const(8, 8)) return null
            val compressed = root(scaled.a) as? Expr.Ext ?: return null
            if (compressed.signed || compressed.width != 8 || compressed.a.width != 4) return null
            val load = root(compressed.a) as? Expr.Load ?: return null
            if (load.width != 4) return null
            return load.address
        }

        fun monitorHubSlot(value: Expr): Long? {
            val indexed = root(decodedSlot(value) ?: return null) as? Expr.Binary ?: return null
            if (indexed.op != BinOp.ADD || indexed.width != 8 || root(indexed.a) != Expr.Entry(objectLocation, 8)) return null
            var offset = root(indexed.b); var signed = false
            repeat(16) {
                offset = when (val x = offset) {
                    is Expr.Ext -> {
                        if (x.a.width < 2) return null
                        if (x.signed && x.a.width == 2) signed = true
                        root(x.a)
                    }
                    is Expr.Trunc -> { if (x.width < 2) return null; root(x.a) }
                    else -> return@repeat
                }
            }
            val slot = offset as? Expr.Load ?: return null
            if (slot.width != 2 || !signed) return null
            val (hub, field) = address(slot.address) ?: return null
            if (field <= 0 || field % 2 != 0L || root(HubPointers.objectOf(hub) ?: return null) != Expr.Entry(objectLocation, 8)) return null
            return field
        }
    }
}
