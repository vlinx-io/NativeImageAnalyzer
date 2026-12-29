package io.vlinx.image.analyzer.ir1.analysis

/** A typed row load followed only by width-preserving copies and valid reference decompression. */
internal object NativeArrayReferenceRoot {
    data class Root(val address: Long, val encoding: NativeValueFlow.Encoding)
    fun find(flow: NativeValueFlow, before: Long, register: String, typedLoads: Set<Long>): Root? {
        val active = hashSetOf<Pair<Long, NativeValueFlow.Location>>()
        fun visit(at: Long, location: NativeValueFlow.Location): Root? {
            val key = at to location
            if (!active.add(key)) return null
            val definitions = flow.reaching(at, location)
            if (definitions.isEmpty()) return null
            val roots = definitions.map { address ->
                val i = flow.instructions[address] ?: return null
                if (address in typedLoads) {
                    if (location !is NativeValueFlow.Location.Register || i.op != "mov" ||
                        NativeScalarEntry.width(i.args[0]) != 4 || NativeValueFlow.register(i.args[0]) != location ||
                        NativeValueFlow.memory(i.args.last())?.bytes != 4) return null
                    Root(address, NativeValueFlow.Encoding.COMPRESSED_REFERENCE)
                } else when (i.op) {
                    "mov" -> {
                        val width = NativeScalarEntry.width(i.args[0])?.takeIf { it in setOf(4, 8) } ?: return null
                        if (NativeScalarEntry.width(i.args.last()) != width) return null
                        val target = NativeValueFlow.register(i.args[0]) ?: NativeValueFlow.stack(i.args[0])
                        if (target != location) return null
                        val source = NativeValueFlow.register(i.args.last()) ?: NativeValueFlow.stack(i.args.last()) ?: return null
                        val root = visit(address, source) ?: return null
                        if (width == 4 && root.encoding != NativeValueFlow.Encoding.COMPRESSED_REFERENCE) return null
                        root
                    }
                    "lea" -> {
                        if (location !is NativeValueFlow.Location.Register || NativeValueFlow.register(i.args[0]) != location ||
                            NativeScalarEntry.width(i.args[0]) != 8) return null
                        val m = NativeValueFlow.memory(i.args.last()) ?: return null
                        if (m.base != "r14" || m.scale != 8 || m.offset != 0L || m.index == null) return null
                        val root = visit(address, NativeValueFlow.Location.Register(m.index)) ?: return null
                        if (root.encoding != NativeValueFlow.Encoding.COMPRESSED_REFERENCE) return null
                        root.copy(encoding = NativeValueFlow.Encoding.ADDRESS)
                    }
                    else -> return null
                }
            }.toSet()
            active.remove(key)
            return roots.singleOrNull()
        }
        return visit(before, NativeValueFlow.Location.Register(register))
    }
}
