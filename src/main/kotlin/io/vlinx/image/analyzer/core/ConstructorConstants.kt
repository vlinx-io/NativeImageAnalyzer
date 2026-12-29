package io.vlinx.image.analyzer.core

/** Constants after a platform constructor need independent field and receiver evidence. */
internal object ConstructorConstants {
    fun assignment(ssa: SsaFunction, superCall: Stmt.Call, receiver: Expr, store: Stmt.Store,
                   base: Expr, type: String?, exits: List<Pair<Stmt, Expr>>): String? {
        val block = ssa.blocks.values.singleOrNull { superCall in it.stmts } ?: return null
        val start = block.stmts.indexOf(superCall)
        val end = block.stmts.indexOf(store)
        if (end <= start || block.stmts.subList(start + 1, end).any {
                it !is Stmt.Assign && it !is Stmt.Store
            }) return null
        // A store on one side of a branch cannot become an unconditional initializer.
        // The sole normal return/throw must deliver the same object after this store.
        val (exit, result) = exits.singleOrNull() ?: return null
        if (block.stmts.indexOf(exit) <= end || !ObjectIdentity.same(receiver, base) ||
            !ObjectIdentity.same(receiver, result)) return null
        val width = when (type) {
            "boolean", "byte" -> 1
            "short", "char" -> 2
            "int" -> 4
            "long" -> 8
            else -> return null // Constants alone do not prove reference or floating types.
        }
        if (store.width != width || store.value.width < width) return null
        val value = ConstantCopies.resolve(store.value)?.value ?: return null
        val bits = SsaBuilder.truncate(value, width)
        return when (type) {
            "boolean" -> when (bits) { 0L -> "false"; 1L -> "true"; else -> null }
            "char" -> "(char) ${bits and 0xffff}"
            "long" -> "${bits}L"
            else -> bits.toString()
        }
    }
}
