package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Incoming Java stack slots use the CodeInfo frame size plus the ABI's initial word. */
internal object StackArguments {
    /** A narrow reaching stack store does not prove a wider argument's bits.
     * In particular, half of a split double must not become a double literal. */
    fun argument(env: Map<Loc, Expr>, location: Loc, type: String): Expr? {
        val value = env[location] ?: return null
        val width = when (type) {
            "long", "double" -> 8
            "int", "float", "boolean", "byte", "short", "char" -> 4
            else -> 0
        }
        return value.takeUnless { location is Loc.Slot && it.width < width }
    }

    fun types(flow: NativeValueFlow, frameSize: Long): List<String>? {
        if (frameSize < 8 || frameSize % 8 != 0L) return null
        val abi = flow.abi
        val semantics = abi.semantics()
        val found = sortedMapOf<Long, MutableSet<String>>()
        for (i in flow.instructions.values) {
            val reads = ArrayList<Expr.Read>()
            fun scan(e: Expr) { SsaBuilder.rewrite(e) { n -> if (n is Expr.Read && n.loc is Loc.Slot) reads.add(n); null } }
            val effects = semantics.effects(X86Semantics.Insn(i.address, i.size.toInt(), i.mnemonic, i.operands))
            for (e in effects) when (e) {
                is Effect.Write -> scan(e.value)
                is Effect.Store -> { scan(e.address); scan(e.value) }
                is Effect.Branch -> scan(e.cond)
                else -> {}
            }
            for (read in reads) {
                val offset = (read.loc as Loc.Slot).offset
                if (offset < frameSize + 8) continue
                if ((offset - frameSize) % 8 != 0L || read.width !in setOf(4, 8)) return null
                val scalarFloat = if (abi.isAarch64) {
                    i.op in setOf("ldr", "ldur", "ldp", "ldnp") &&
                        i.args.firstOrNull()?.let { Aarch64Semantics.fp(it) != null } == true
                } else {
                    i.op.removePrefix("v") in floatingReads
                }
                val type = if (scalarFloat) (if (read.width == 4) "float" else "double") else if (read.width == 4) "int" else "long?"
                found.getOrPut((offset - frameSize - 8) / 8) { HashSet() }.add(type)
            }
        }
        if (found.isEmpty()) return emptyList()
        // Gaps have no independent width or register-bank evidence.
        if (found.keys.withIndex().any { (index, slot) -> slot != index.toLong() }) return null
        return found.values.map { it.singleOrNull() ?: return null }
    }

    private val floatingReads = setOf("movss", "movsd", "addss", "addsd", "subss", "subsd", "mulss", "mulsd", "divss", "divsd",
        "sqrtss", "sqrtsd", "minss", "minsd", "maxss", "maxsd", "ucomiss", "ucomisd", "comiss", "comisd",
        "cvtss2sd", "cvtsd2ss", "cvttss2si", "cvttsd2si", "cvtss2si", "cvtsd2si")
}
