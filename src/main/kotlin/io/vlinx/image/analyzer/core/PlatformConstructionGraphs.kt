package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.core.PrivateConstructionGraphs as G

/** Replace a closed, unobserved allocation graph only when an independently
 * identified native no-argument constructor produces the same graph. */
internal class PlatformConstructionGraphs(
    private val binary: BinaryFile,
    private val function: SsaFunction,
    private val calls: MutableMap<CallSite, CorePipeline.ResolvedCall>,
    private val constant: (Expr) -> Long?,
    private val bytes: (Expr, Int) -> ByteArray?,
) {
    private val abi = function.abi
    private val proof = MonitorLayout.Proof(abi.intArg(0))
    private val hubs = Hubs.of(binary)

    private fun address(e: Expr) = proof.address(e)
    private fun thread(e: Expr) = address(e)?.first?.let(TargetAbi::isThreadEntry) == true
    private fun fresh(e: Expr): Pair<CallSite, Long>? {
        val (base, offset) = address(e) ?: return null
        val result = base as? Expr.CallResult ?: return null
        if (!TargetAbi.isIntReturn(result.loc) || result.width != 8) return null
        return result.call to offset
    }

    private fun allocation(site: CallSite): G.Allocation? {
        if (site.handlers.isNotEmpty()) return null
        val call = calls[site] ?: return null
        if (call.delegation == "alloc" && call.args.isEmpty()) {
            val size = hubs.instanceSize(call.sig.owner) ?: return null
            return G.Allocation(site, call.sig.owner, size)
        }
        if (call.sig.owner != "<new>" || call.sig.name != "array" || call.args.size != 1 ||
            constant(call.args.single()) != 0L) return null
        val header = site.env[abi.intArg(0)]?.let(constant) ?: return null
        val hub = hubs.hubOfHeader(header) ?: return null
        val size = hubs.arrayContentSize(hub.offset, 0) ?: return null
        if (size !in 8..4096) return null
        return G.Allocation(site, call.sig.returnType, size.toInt(), emptyArray = true)
    }

    /** Inspect definitions as well as uses: an unused volatile/observable read
     * is still an observation. Fresh-object header reads are GC barriers only;
     * no Java field read is allowed in this private region. */
    private fun safeReads(e: Expr, allocated: Set<CallSite>): Boolean {
        val seen = hashSetOf<SsaValue>()
        var safe = true
        fun visit(value: Expr) {
            SsaBuilder.rewrite(value) { node ->
                if (node is Expr.Use) {
                    if (seen.add(node.value)) {
                        node.value.def?.let(::visit)
                        node.value.phiInputs?.values?.forEach(::visit)
                    }
                    Expr.Const(0, node.width)
                } else if (node is Expr.Load) {
                    val pointer = proof.root(node.address) as? Expr.Const
                    val location = fresh(node.address)
                    val addr = address(node.address)
                    val heapOff = addr?.takeIf { TargetAbi.isHeapBaseEntry(it.first) }?.second
                    val staticField = heapOff != null && StaticFields.of(binary).locate(heapOff, node.width) != null
                    if (!thread(node.address) &&
                        !staticField &&
                        !(pointer != null && binary.isReadOnlyMemory(pointer.value, node.width)) &&
                        !(node.width == 4 && location?.second == 0L && location.first in allocated)) safe = false
                    Expr.Const(0, node.width)
                } else null
            }
        }
        visit(e)
        return safe
    }

    /** Maximal acyclic chains; conditional edges and joins are boundaries. */
    private fun chains(): List<List<Stmt>> {
        val seen = hashSetOf<Long>()
        val result = arrayListOf<List<Stmt>>()
        for (start in function.blocks.keys) {
            val block = function.blocks.getValue(start)
            if (block.pred.size == 1 && function.blocks[block.pred.single()]?.succ?.size == 1) continue
            var at = start
            val statements = arrayListOf<Stmt>()
            while (seen.add(at)) {
                val next = function.blocks.getValue(at)
                statements.addAll(next.stmts)
                val successor = next.succ.singleOrNull() ?: break
                if (function.blocks[successor]?.pred?.size != 1) break
                at = successor
            }
            result.add(statements)
        }
        return result
    }

    private fun regions(): List<G.Region> {
        if (function.unsupported.isNotEmpty()) return emptyList()
        val result = arrayListOf<G.Region>()
        for (chain in chains()) {
            var allocations = linkedMapOf<CallSite, G.Allocation>()
            var writes = arrayListOf<G.Write>()
            fun finish() {
                if (allocations.isNotEmpty()) result.add(G.Region(allocations, writes))
                allocations = linkedMapOf(); writes = arrayListOf()
            }
            for (st in chain) {
                val accepted = when (st) {
                    is Stmt.Call -> allocation(st.site)?.let { node -> allocations[st.site] = node; true } ?: false
                    is Stmt.Assign -> st.value.def?.let { safeReads(it, allocations.keys) } ?: true
                    is Stmt.Store -> {
                        val where = fresh(st.target)
                        if (thread(st.target)) safeReads(st.value, allocations.keys)
                        else if (where == null || where.first !in allocations || where.second !in 4..4096 ||
                            !safeReads(st.value, allocations.keys)) false
                        else {
                            val reference = G.reference(st.value, st.width)
                            val value = if (reference != null && reference in allocations) G.Value.Reference(reference)
                                else bytes(st.value, st.width)?.let { G.Value.Bytes(it.toList()) } ?: G.Value.Unknown
                            writes.add(G.Write(where.first, where.second.toInt(), st.width, value, st)); true
                        }
                    }
                    else -> false
                }
                if (!accepted) finish()
            }
            finish()
        }
        return result
    }

    fun template(owner: String): G.Graph? {
        val regions = regions()
        val region = regions.singleOrNull() ?: return null
        val all = function.blocks.values.flatMap { it.stmts }
        if (all.any { st -> when (st) {
                is Stmt.Call -> st.site !in region.allocations
                is Stmt.Store -> !thread(st.target) && region.writes.none { it.statement === st }
                is Stmt.Assign -> st.value.def?.let { !safeReads(it, region.allocations.keys) } == true
                is Stmt.Return -> false
                else -> true
            } }) return null
        val returns = all.filterIsInstance<Stmt.Return>()
        if (returns.size != 1) return null
        val (root, offset) = TargetAbi.intReturn(returns.single().env)?.let(::fresh) ?: return null
        if (offset != 0L || region.allocations[root]?.type != owner) return null
        return G.graph(region, root, wholeRegion = true)
    }

    fun collapse(template: (String) -> G.Graph?) {
        for (region in regions()) for ((site, node) in region.allocations) {
            if (node.emptyArray || calls[site]?.delegation != "alloc" ||
                !(hubs.isPlatformClass(node.type) || RuntimeDependencies.contains(binary, node.type))) continue
            val actual = G.graph(region, site, wholeRegion = false)
            if (actual == null) {
                if (System.getenv("NIA_CTOR_DEBUG") == "1") io.vlinx.logging.Logger.INFO("pcg ${node.type}: null actual graph")
                continue
            }
            if (actual.nodes.isEmpty()) continue
            if (actual.nodes.size == 1) {
                val rs = actual.states[actual.root] ?: continue
                if (rs.constants.isEmpty() && rs.references.isEmpty()) continue
            }
            if (actual.nodes.any { (at, _) -> calls[at]?.delegation == "alloc-merged" }) continue
            val expected = template(node.type)
            if (expected == null) {
                if (System.getenv("NIA_CTOR_DEBUG") == "1") io.vlinx.logging.Logger.INFO("pcg ${node.type}: null template")
                continue
            }
            if (!G.equivalent(expected, actual)) {
                if (System.getenv("NIA_CTOR_DEBUG") == "1") io.vlinx.logging.Logger.INFO("pcg ${node.type}: mismatch expected=$expected actual=$actual")
                continue
            }
            val stores = region.writes.filter { it.owner in actual.nodes }.mapNotNull { it.statement }.toSet()
            val children = actual.nodes.keys - site
            // Only semantic uses matter here; dead SSA copies disappear during
            // pruning. A live copy is reached from its eventual consumer below.
            val uses = arrayListOf<Pair<Expr, Int>>()
            for (block in function.blocks.values) for (st in block.stmts) when (st) {
                is Stmt.Assign -> st.value.def?.takeUnless { safeReads(it, region.allocations.keys) }
                    ?.let { uses.add(it to it.width) }
                is Stmt.Store -> if (st !in stores) { uses.add(st.target to 8); uses.add(st.value to st.width) }
                is Stmt.Call -> if (st.site !in children) {
                    val call = calls[st.site]
                    (call?.takeUnless { it.delegation == "unresolved" || it.delegation?.startsWith("virtual:") == true }
                        ?.args ?: st.site.env.values).forEach { uses.add(it to it.width) }
                    st.site.indirect?.let { uses.add(it to 8) }
                }
                is Stmt.Branch -> uses.add(st.cond to st.cond.width)
                is Stmt.Return -> st.env.values.forEach { uses.add(it to it.width) }
                is Stmt.Intrinsic -> st.args.forEach { uses.add(it to it.width) }
                else -> {}
            }
            if (ResultUses.calls(uses).any { it in children }) continue
            // Consume the complete proof atomically. When the constructor itself is
            // not directly accessible (e.g. package-private DefaultRestClientBuilder),
            // rewrite the root allocation to the proved public factory (RestClient.builder()).
            expected.factory?.let { factorySig ->
                calls[site] = calls.getValue(site).copy(sig = factorySig, delegation = "alloc-reflected", args = emptyList())
            }
            for (child in children) calls[child] = calls.getValue(child).copy(delegation = "alloc-merged", args = emptyList())
            for (block in function.blocks.values) block.stmts.removeAll { it in stores }
        }
    }
}
