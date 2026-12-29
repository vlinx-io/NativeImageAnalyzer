package io.vlinx.image.analyzer.core

/** State of a private allocation region. Offsets are supplied by an independent
 * native constructor factory, never inferred from a Java field's name/type. */
internal object PrivateConstructionGraphs {
    data class Allocation(val site: CallSite, val type: String, val size: Int, val emptyArray: Boolean = false)
    sealed interface Value {
        data class Bytes(val bytes: List<Byte>) : Value
        data class Reference(val site: CallSite) : Value
        data object Unknown : Value
    }
    data class Write(val owner: CallSite, val offset: Int, val width: Int, val value: Value, val statement: Stmt.Store? = null)
    data class Region(val allocations: Map<CallSite, Allocation>, val writes: List<Write>)
    data class State(val constants: Map<Int, Byte>, val references: Map<Int, CallSite>)
    data class Graph(
        val root: CallSite,
        val nodes: Map<CallSite, Allocation>,
        val states: Map<CallSite, State>,
        val factory: CoreSignature? = null
    )
    private sealed interface Cell {
        data class Constant(val value: Byte) : Cell
        data class Reference(val site: CallSite, val byte: Int) : Cell
        data object Unknown : Cell
    }

    /** The region prover must have excluded observations/escapes. Only within
     * that region may initial zeroing be overwritten by the final references. */
    fun graph(region: Region, root: CallSite, wholeRegion: Boolean): Graph? {
        if (root !in region.allocations || region.allocations.any { (site, node) ->
                node.site !== site || node.size !in 8..4096
            }) return null
        val bytes = region.allocations.keys.associateWith { hashMapOf<Int, Cell>() }
        for (write in region.writes) {
            val owner = region.allocations[write.owner] ?: return null
            if (owner.emptyArray || write.width <= 0 || write.offset < 4 ||
                write.offset.toLong() + write.width > owner.size) return null
            val data = bytes.getValue(write.owner)
            when (val value = write.value) {
                is Value.Bytes -> {
                    if (value.bytes.size != write.width) return null
                    value.bytes.forEachIndexed { index, byte -> data[write.offset + index] = Cell.Constant(byte) }
                }
                is Value.Reference -> {
                    if (write.width != 4 || write.offset % 4 != 0 || value.site !in region.allocations) return null
                    repeat(4) { data[write.offset + it] = Cell.Reference(value.site, it) }
                }
                Value.Unknown -> repeat(write.width) { data[write.offset + it] = Cell.Unknown }
            }
        }
        fun state(site: CallSite): State? {
            val data = bytes.getValue(site)
            val constants = linkedMapOf<Int, Byte>()
            val references = linkedMapOf<Int, CallSite>()
            for ((offset, cell) in data) when (cell) {
                is Cell.Constant -> if (cell.value != 0.toByte()) constants[offset] = cell.value
                Cell.Unknown -> return null
                is Cell.Reference -> {
                    val first = offset - cell.byte
                    if ((0..3).any { data[first + it] != Cell.Reference(cell.site, it) }) return null
                    references[first] = cell.site
                }
            }
            return State(constants, references)
        }
        val states = linkedMapOf<CallSite, State>()
        val todo = ArrayDeque(listOf(root))
        while (todo.isNotEmpty()) {
            val site = todo.removeFirst()
            if (site in states) continue
            val value = state(site) ?: return null
            states[site] = value; todo.addAll(value.references.values)
        }
        if (wholeRegion && states.keys != region.allocations.keys) return null
        // A child retained elsewhere would still refer to the removed native
        // allocation. The public root may be linked into another private object.
        if (region.writes.any { write ->
                val child = (write.value as? Value.Reference)?.site
                child != null && child !== root && child in states && write.owner !in states
            }) return null
        return Graph(root, region.allocations.filterKeys { it in states }, states)
    }

    /** Preserve both aliasing and distinct identities, in addition to every
     * native slot and constant byte. Equal child types alone are insufficient. */
    fun equivalent(template: Graph, candidate: Graph): Boolean {
        if (template.nodes.size != candidate.nodes.size || template.nodes.isEmpty()) return false
        if (template.nodes.size == 1) {
            val rs = template.states[template.root] ?: return false
            if (rs.constants.isEmpty() && rs.references.isEmpty()) return false
        }
        val mapped = hashMapOf<CallSite, CallSite>()
        val reverse = hashMapOf<CallSite, CallSite>()
        val todo = ArrayDeque(listOf(template.root to candidate.root))
        while (todo.isNotEmpty()) {
            val (expected, actual) = todo.removeFirst()
            val previous = mapped[expected]
            if (previous != null) { if (previous !== actual) return false else continue }
            if (actual in reverse) return false
            mapped[expected] = actual; reverse[actual] = expected
            val a = template.nodes[expected] ?: return false
            val b = candidate.nodes[actual] ?: return false
            if (a.type != b.type || a.size != b.size || a.emptyArray != b.emptyArray) return false
            val x = template.states[expected] ?: return false
            val y = candidate.states[actual] ?: return false
            if (x.constants != y.constants || x.references.keys != y.references.keys) return false
            x.references.forEach { (slot, child) -> todo.add(child to y.references.getValue(slot)) }
        }
        return mapped.size == template.nodes.size
    }

    /** SVM's compressed-reference representation, with all four stored bytes
     * demanded. A truncation of an arbitrary native pointer does not qualify. */
    fun reference(value: Expr, width: Int): CallSite? {
        if (width != 4) return null
        val proof = MonitorLayout.Proof(TargetAbi.current().intArg(0))
        val shift = proof.low(value, 4) as? Expr.Binary ?: return null
        if (shift.op != BinOp.SHR || shift.width != 8 ||
            (proof.root(shift.b) as? Expr.Const)?.value != 3L) return null
        val difference = proof.root(shift.a) as? Expr.Binary ?: return null
        if (difference.op != BinOp.SUB || difference.width != 8 ||
            !TargetAbi.isHeapBaseEntry(proof.root(difference.b))) return null
        val (base, offset) = proof.address(difference.a) ?: return null
        return (base as? Expr.CallResult)?.takeIf { offset == 0L && TargetAbi.isIntReturn(it.loc) && it.width == 8 }?.call
    }
}
