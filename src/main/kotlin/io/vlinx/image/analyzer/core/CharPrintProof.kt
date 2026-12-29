package io.vlinx.image.analyzer.core

/** Native storage proof for the required print(char) case. No source values or
 * guessed register inputs: both compact-string encodings must store the same
 * low 16 bits, and the Latin-1 path must be guarded by the actual high-byte test. */
internal object CharPrintProof {
    data class Buffer(val site: CallSite, val block: Long, val coder: Int, val value: Expr)
    data class Character(val value: Expr, val buffers: Set<CallSite>, val stores: Set<Stmt.Store>)
    private val roots get() = ExpressionRoots()
    fun root(e: Expr): Expr = roots.resolve(e)
    fun low(e: Expr, width: Int, depth: Int = 0): Expr? {
        if (depth > 64 || e.width < width) return null
        val x = root(e)
        return when (x) {
            is Expr.Trunc -> if (x.width >= width) low(x.a, width, depth + 1) else null
            is Expr.Ext -> if (x.a.width >= width) low(x.a, width, depth + 1) else null
            else -> x
        }
    }
    fun constant(e: Expr): Long? = (low(e, minOf(4, e.width)) as? Expr.Const)?.value
    /** Preserve the evaluation identity of reads and computed values. Two SSA
     * loads of one address can observe different values; expanding a captured
     * load into the replacement call would also move it past intervening stores. */
    fun source(e: Expr, width: Int, seen: Set<SsaValue> = emptySet(), depth: Int = 0): Expr? {
        if (depth > 64 || e.width < width) return null
        fun next(x: Expr, path: Set<SsaValue> = seen) = source(x, width, path, depth + 1)
        return when (e) {
            is Expr.Trunc -> next(e.a)
            is Expr.Ext -> next(e.a)
            is Expr.Use -> {
                if (e.value in seen) return null
                val path = seen + e.value
                val def = e.value.def
                when (def) {
                    null -> {
                        val inputs = e.value.phiInputs?.values ?: return null
                        if (inputs.isEmpty()) return null
                        val sources = inputs.map { next(it, path) }
                        // A real merge (including a loop-carried value) is also
                        // an evaluated value. Only homogeneous copies disappear.
                        sources.takeIf { it.none { x -> x == null } }?.distinct()?.singleOrNull() ?: e
                    }
                    is Expr.Use, is Expr.Const, is Expr.Entry -> next(def, path)
                    is Expr.Trunc, is Expr.Ext -> {
                        val operand = if (def is Expr.Trunc) def.a else (def as Expr.Ext).a
                        if (operand.width < width) return null
                        var read = false
                        SsaBuilder.rewrite(def) { n ->
                            if (n is Expr.Load || n is Expr.CallResult || n is Expr.Caught) read = true
                            null
                        }
                        if (read) e else next(def, path)
                    }
                    else -> e
                }
            }
            else -> e
        }
    }
    fun address(e: Expr): Pair<Expr, Long> {
        val x = root(e)
        return if (x is Expr.Binary && x.op == BinOp.ADD && root(x.b) is Expr.Const)
            root(x.a) to (root(x.b) as Expr.Const).value else x to 0L
    }
    fun dominates(f: SsaFunction, a: Long, b: Long): Boolean {
        var x: Long? = b; val seen = HashSet<Long>()
        while (x != null && seen.add(x)) { if (x == a) return true; x = f.blocks[x]?.idom }
        return false
    }
    /** One static call site in a loop does not prove one dynamic invocation. */
    fun acyclic(f: SsaFunction, region: Set<Long>): Boolean {
        val active = HashSet<Long>(); val done = HashSet<Long>()
        fun visit(b: Long): Boolean {
            if (b !in region || b in done) return true
            if (!active.add(b)) return false
            if (f.blocks[b]?.succ?.any { !visit(it) } == true) return false
            active.remove(b); done.add(b); return true
        }
        return region.all(::visit)
    }
    fun character(f: SsaFunction, array: Expr, coder: Expr,
                  allocatedType: (CallSite) -> String?): Character? {
        val a = root(array) as? Expr.Use ?: return null
        val c = low(coder, 1) as? Expr.Use ?: return null
        val ap = a.value.phiInputs ?: return null
        val cp = c.value.phiInputs ?: return null
        if (ap.size != 2 || ap.keys != cp.keys || a.value.block != c.value.block) return null
        val writes = f.blocks.values.flatMap { b -> b.stmts.filterIsInstance<Stmt.Store>().map { b.start to it } }
        val buffers = ArrayList<Buffer>(); val consumed = HashSet<Stmt.Store>()
        for ((edge, input) in ap) {
            val result = root(input) as? Expr.CallResult ?: return null
            if (!TargetAbi.isIntReturn(result.loc) || allocatedType(result.call) != "byte[]") return null
            val encoding = constant(cp.getValue(edge))?.toInt() ?: return null
            if (encoding !in 0..1) return null
            val length = result.call.env[f.abi.intArg(1)]?.let(::constant) ?: return null
            if (length != (1L shl encoding)) return null
            val onArray = writes.filter { address(it.second.target).first == result }
            if (onArray.isEmpty() || onArray.map { it.first }.distinct() != listOf(edge)) return null
            if (onArray.any { (_, st) -> address(st.target).second != 8L || st.width != length.toInt() }) return null
            // The only allowed overwritten bytes are the fresh buffer's zero initialization.
            if (onArray.dropLast(1).any { constant(it.second.value) != 0L }) return null
            val last = onArray.last().second
            val stored = root(last.value) as? Expr.Trunc ?: return null
            if (stored.width != length.toInt()) return null
            val value = source(stored.a, 2) ?: return null
            val home = f.blocks.values.singleOrNull { b -> b.stmts.any { it is Stmt.Call && it.site === result.call } } ?: return null
            if (!dominates(f, home.start, edge)) return null
            buffers.add(Buffer(result.call, home.start, encoding, value)); consumed.addAll(onArray.map { it.second })
        }
        if (buffers.map { it.coder }.toSet() != setOf(0, 1) || buffers.map { it.value }.distinct().size != 1) return null
        val input = buffers.first().value
        // Require the actual branch on the char's high byte, with each buffer
        // dominated by its corresponding edge. A byte store alone loses bits.
        val guarded = f.blocks.values.any { b -> b.stmts.filterIsInstance<Stmt.Branch>().any branch@ { br ->
            if (br.taken == br.fallthrough) return@branch false
            val cond = root(br.cond) as? Expr.Cond ?: return@branch false
            val flag = root(cond.flags) as? Expr.Flags ?: return@branch false
            if (flag.kind != FlagKind.TEST || flag.operandWidth != 4 || flag.b.width != 4 || cond.cc !in setOf(Cc.E, Cc.NE) || constant(flag.b) != -256L) return@branch false
            // The test must use a zero-extended 16-bit character (not an arbitrary int).
            var tested = root(flag.a)
            if (tested is Expr.Trunc && tested.width == 4) tested = root(tested.a)
            while (tested is Expr.Ext && !tested.signed) tested = root(tested.a)
            if (tested !is Expr.Trunc || tested.width != 2 || source(tested.a, 2) != input) return@branch false
            buffers.all { v ->
                val zero = v.coder == 0
                val success = if (zero == (cond.cc == Cc.E)) br.taken else br.fallthrough
                dominates(f, b.start, v.block) && dominates(f, success, v.block)
            }
        } }
        return if (guarded) Character(input, buffers.map { it.site }.toSet(), consumed) else null
    }
}
