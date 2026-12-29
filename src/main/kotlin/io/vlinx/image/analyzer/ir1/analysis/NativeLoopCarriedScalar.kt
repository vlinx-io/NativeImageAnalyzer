package io.vlinx.image.analyzer.ir1.analysis

/** A copied scalar depends on a cyclic arithmetic definition, so a constant
 * from one traversal cannot stand for the value on every execution. */
internal class NativeLoopCarriedScalar(private val flow: NativeValueFlow) {
    private val scalar = NativeScalarFlow(flow)
    private val cyclic = HashMap<Long, Boolean>()
    private fun isCyclic(address: Long): Boolean = cyclic.getOrPut(address) {
        val todo = ArrayDeque<Long>(); todo.addAll(flow.successors[address].orEmpty())
        val seen = HashSet<Long>(); var found = false
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (at == address) { found = true; break }
            if (seen.add(at)) todo.addAll(flow.successors[at].orEmpty())
        }
        found
    }
    fun dependsOnLoop(before: Long, operand: String): Boolean {
        val value = scalar.value(before, operand) ?: return false
        val atom = value.atom ?: return false
        val definitions = if (atom.alternatives.isEmpty()) setOf(atom.address) else atom.alternatives.map { it.address }.toSet()
        return definitions.any { address ->
            flow.instructions[address]?.op in setOf("inc", "dec", "add", "sub", "lea", "imul", "xor", "and", "or", "shl", "shr", "sar", "neg", "not") && isCyclic(address)
        }
    }
}
