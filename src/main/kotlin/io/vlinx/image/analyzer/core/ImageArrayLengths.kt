package io.vlinx.image.analyzer.core

/** 只折叠已证实镜像数组的长度；readLength 对未知对象返回 null。 */
internal object ImageArrayLengths {
    fun fold(ssa: SsaFunction, readLength: (Long) -> Int?): SsaFunction {
        val added = ArrayList<SsaValue>()
        val firstId = (ssa.values.maxOfOrNull { it.id } ?: -1) + 1
        val memo = HashMap<Pair<SsaValue, Long>, Expr?>()
        fun length(e: Expr, offset: Long, seen: Set<SsaValue>): Expr? {
            if (e is Expr.Use) {
                val v = e.value
                if (v in seen) return null
                val key = v to offset
                if (key in memo) return memo[key]
                val result = if (v.def != null) length(v.def!!, offset, seen + v) else {
                    // 区域合并会删除块，却保留旧值表。不能用已退役的 phi 重新创建分支。
                    val block = ssa.blocks[v.block] ?: return null
                    val original = v.phiInputs ?: return null
                    if (v !in block.phis || original.isEmpty() || original.keys != block.pred) return null
                    val inputs = original.mapValues { (_, a) -> length(a, offset, seen + v) }
                    if (inputs.values.any { it == null }) null
                    else if (inputs.values.distinct().size == 1) inputs.values.first()
                    else {
                        val phi = SsaValue(firstId + added.size, v.loc, 4, v.block, v.address)
                        phi.phiInputs = inputs.mapValues { it.value!! }.toMutableMap()
                        added.add(phi); block.phis.add(phi)
                        Expr.Use(phi)
                    }
                }
                memo[key] = result
                return result
            }
            if (e is Expr.Binary && e.op == BinOp.ADD) {
                (e.b as? Expr.Const)?.let { return length(e.a, offset + it.value, seen) }
                (e.a as? Expr.Const)?.let { return length(e.b, offset + it.value, seen) }
            }
            if (e !is Expr.Entry || !TargetAbi.isHeapBase(e.loc)) return null
            return readLength(offset - 4)?.let { Expr.Const(it.toLong(), 4) }
        }
        fun replace(e: Expr): Expr = SsaBuilder.rewrite(e) { n ->
            if (n is Expr.Load && n.width == 4) length(n.address, 0, emptySet()) else null
        }
        for (v in ssa.values) {
            v.def = v.def?.let(::replace)
            v.phiInputs?.replaceAll { _, e -> replace(e) }
        }
        return if (added.isEmpty()) ssa else SsaFunction(ssa.entry, ssa.blocks, ssa.values + added, ssa.unsupported, ssa.abi)
    }
}
