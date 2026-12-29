package io.vlinx.image.analyzer.core

/** Storage requirements on a reference whose original nominal class is unknown.
 * Interfaces express these requirements without inventing a class identity or
 * wrapping objects (which would lose sharing with independently typed aliases). */
internal class StructuralFields {
    data class Slot(val offset: Long, val width: Int, val type: String) {
        val getter get() = "nia\$read_${offset.toString(16)}_$type"
        fun bridge(field: String) = "public $type $getter() { return this.$field; }"
    }
    private val reads = linkedMapOf<Pair<String, Long>, MutableSet<Slot>>()
    private val blocked = hashSetOf<Pair<String, Long>>()

    fun block(key: Pair<String, Long>): Boolean = blocked.add(key)
    fun read(key: Pair<String, Long>, offset: Long, width: Int, kinds: Set<String>): Boolean {
        if (offset < 4 || "ref" in kinds || width !in setOf(1, 2, 4, 8)) return block(key)
        val type = if ("fp" in kinds) when (width) { 4 -> "float"; 8 -> "double"; else -> return block(key) }
            else when (width) { 1 -> "byte"; 2 -> "short"; 4 -> "int"; else -> "long" }
        return reads.getOrPut(key) { linkedSetOf() }.add(Slot(offset, width, type))
    }

    fun slots(keys: Collection<Pair<String, Long>>): List<Slot>? {
        if (keys.any { it in blocked }) return null
        val slots = keys.flatMap { reads[it].orEmpty() }.distinct().sortedBy { it.offset }
        if (slots.isEmpty() || slots.zipWithNext().any { (a, b) -> a.offset + a.width > b.offset }) return null
        return slots
    }

    companion object {
        /** Follow values, not the addresses of primitive loads. */
        fun references(expression: Expr, source: (Expr) -> Set<Pair<String, Long>>): Set<Pair<String, Long>> {
            val out = linkedSetOf<Pair<String, Long>>()
            val seen = hashSetOf<SsaValue>()
            fun visit(e: Expr) {
                if (nullComparison(e)) return
                val fields = source(e)
                if (fields.isNotEmpty()) { out.addAll(fields); return }
                when (e) {
                    is Expr.Use -> if (seen.add(e.value)) {
                        e.value.def?.let(::visit) ?: e.value.phiInputs?.values?.forEach(::visit)
                    }
                    is Expr.Load -> {} // Only the loaded scalar escapes, not its receiver.
                    is Expr.Ext -> visit(e.a)
                    is Expr.Trunc -> visit(e.a)
                    is Expr.Unary -> visit(e.a)
                    is Expr.Binary -> { visit(e.a); visit(e.b) }
                    is Expr.Insert -> { visit(e.a); visit(e.b) }
                    is Expr.Flags -> { visit(e.a); visit(e.b) }
                    is Expr.Cond -> visit(e.flags)
                    is Expr.BoolToInt -> visit(e.cond)
                    is Expr.Select -> { visit(e.cond); visit(e.yes); visit(e.no) }
                    is Expr.Float -> e.args.forEach(::visit)
                    is Expr.Apply -> e.args.forEach(::visit)
                    else -> {}
                }
            }
            visit(expression)
            return out
        }

        fun name(owner: String, offset: Long) = "$owner\$nia\$ref_${offset.toString(16)}"
        fun declaration(type: String, slots: List<Slot>): String =
            "// Native field access contract; original reference class is unknown.\n" +
                "public interface ${type.substringAfterLast('.')} {\n" +
                slots.joinToString("\n") { "    ${it.type} ${it.getter}();" } + "\n}"

        /** Split a compressed-reference address without needing a nominal type. */
        fun address(expression: Expr): Pair<Expr, Long>? {
            val roots = ExpressionRoots()
            val terms = arrayListOf<Expr>()
            fun flatten(e: Expr) {
                val x = roots.resolve(e)
                if (x is Expr.Binary && x.op == BinOp.ADD && x.width == 8) { flatten(x.a); flatten(x.b) }
                else terms.add(x)
            }
            flatten(expression)
            val heap = terms.singleOrNull { TargetAbi.isHeapBaseEntry(it) } ?: return null
            val scaled = terms.filterIsInstance<Expr.Binary>().singleOrNull {
                it.op == BinOp.MUL && it.width == 8 && roots.resolve(it.b) == Expr.Const(8, 8)
            } ?: return null
            if (terms.any { it != heap && it !== scaled && it !is Expr.Const }) return null
            return Expr.Binary(BinOp.ADD, heap, scaled, 8) to terms.filterIsInstance<Expr.Const>().sumOf { it.value }
        }

        fun nullComparison(e: Expr): Boolean {
            val roots = ExpressionRoots()
            val cond = roots.resolve(e) as? Expr.Cond ?: return false
            if (cond.cc !in setOf(Cc.E, Cc.NE)) return false
            val flags = roots.resolve(cond.flags) as? Expr.Flags ?: return false
            if (flags.operandWidth == 4) return when (flags.kind) {
                FlagKind.TEST -> ObjectIdentity.same(flags.a, flags.b)
                FlagKind.CMP -> ConstantCopies.resolve(flags.a)?.value == 0L || ConstantCopies.resolve(flags.b)?.value == 0L
                else -> false
            }
            return flags.operandWidth == 8 && flags.kind == FlagKind.CMP &&
                (TargetAbi.isHeapBaseEntry(roots.resolve(flags.a)) || TargetAbi.isHeapBaseEntry(roots.resolve(flags.b)))
        }
    }
}
