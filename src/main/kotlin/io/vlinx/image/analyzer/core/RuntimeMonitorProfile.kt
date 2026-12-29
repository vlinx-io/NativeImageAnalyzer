package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization

/** A partial exit is usable only as part of a proved complete release region.
 * Discover its mode and queue-head storage from the implementation reached by
 * the runtime foreign-call wrapper, rather than treating its name as an unlock. */
internal data class RuntimeMonitorProfile(val layout: MonitorLayout, val enter: Long, val exit: Long,
                                         val signalExit: Long, val signalMode: Int, val headSlot: Long,
                                         val signalNext: Long, val queue: MonitorQueueLayout) {
    fun objectMonitorSlot(binary: BinaryFile, type: String): Long? {
        val hubs = Hubs.of(binary)
        val types = hubs.allHubs().filter { hubs.isSubtype(it.name, type) }
        if (types.isEmpty()) return null
        return types.map { hub ->
            val size = hubs.instanceSize(hub.name) ?: return null
            val bytes = try { binary.readHeapBytes(hub.offset + layout.hubMonitorSlot, 2) } catch (_: Exception) { return null }
            val offset = ((bytes[0].toInt() and 255) or ((bytes[1].toInt() and 255) shl 8)).toShort().toLong()
            if (offset < 4 || offset % 4 != 0L || offset + 4 > size) return null
            offset
        }.distinct().singleOrNull()
    }

    companion object {
        private const val SUPPORT = "com.oracle.svm.core.monitor.MultiThreadedMonitorSupport"
        private const val SIGNAL = "com.oracle.svm.core.monitor.JavaMonitorQueuedSynchronizer.signalNext"
        private val cache = java.util.WeakHashMap<BinaryFile, RuntimeMonitorProfile?>()

        fun of(binary: BinaryFile): RuntimeMonitorProfile? = synchronized(cache) {
            if (cache.containsKey(binary)) cache[binary] else discover(binary).also { cache[binary] = it }
        }

        private fun discover(binary: BinaryFile): RuntimeMonitorProfile? {
            val abi = TargetAbi.of(binary)
            val mapping = binary.svmMapping()
            val methods = mapping.getMappedMethods().values
            val enter = methods.singleOrNull { it.qualifiedName == "$SUPPORT.slowPathMonitorEnter" }?.address ?: return null
            val exit = methods.singleOrNull { it.qualifiedName == "$SUPPORT.slowPathMonitorExit" }?.address ?: return null
            fun graph(address: Long): Pair<io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow, SsaFunction>? {
                val flow = NativeStaticInitialization.graph(binary, address) ?: return null
                val ssa = try { SsaBuilder(flow, abi).build() } catch (_: Exception) { return null }
                return (flow to ssa).takeIf { ssa.unsupported.isEmpty() }
            }
            fun calls(f: SsaFunction) = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
            val arg0 = abi.intArg(0); val arg1 = abi.intArg(1); val arg2 = abi.intArg(2)
            val wrapper = graph(enter)?.second ?: return null
            val implementations = calls(wrapper).mapNotNull { call ->
                val target = call.site.target ?: return@mapNotNull null
                val info = mapping.getMethodInfo(target) ?: return@mapNotNull null
                if (info.methodName != "monitorEnter" || !Hubs.of(binary).isSubtype(info.className, SUPPORT)) return@mapNotNull null
                val argument = call.site.env[arg1] ?: return@mapNotNull null
                if (!MonitorIdentity.same(argument, Expr.Entry(arg0, 8))) return@mapNotNull null
                val (flow, f) = graph(target) ?: return@mapNotNull null
                MonitorLayout.fromEnter(flow, f, arg1)?.let { info.className to it }
            }.distinct()
            val (provider, layout) = implementations.singleOrNull() ?: return null
            val partial = methods.singleOrNull { it.className == provider && it.methodName == "slowPathMonitorExit" }?.address ?: return null
            val partialGraph = graph(partial)?.second ?: return null
            val proof = MonitorLayout.Proof(arg1)
            val delegated = calls(partialGraph).filter { call ->
                val info = call.site.target?.let(mapping::getMethodInfo)
                info?.className == provider &&
                    call.site.env[arg1]?.let { MonitorIdentity.same(it, Expr.Entry(arg0, 8)) } == true &&
                    call.site.env[arg2]?.let { proof.low(it, 4) == Expr.Entry(arg1, 8) } == true
            }.singleOrNull() ?: return null
            val body = graph(delegated.site.target ?: return null)?.second ?: return null
            val signalTarget = methods.singleOrNull { it.qualifiedName == SIGNAL }?.address ?: return null
            val (signalFlow, signalBody) = graph(signalTarget) ?: return null
            val queue = MonitorQueueLayout.fromSignal(signalFlow, signalBody, abi) ?: return null
            val unpark = methods.singleOrNull { it.qualifiedName == "java.util.concurrent.locks.LockSupport.unpark" }?.address
            val waiter = unpark?.let { InlinedMonitorSignal.waiterSlot(signalBody, queue, it, abi) }
            val bodyFlow = graph(delegated.site.target!!)?.first ?: return null
            val modes = body.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Branch>().mapNotNull { branch ->
                modeComparison(branch.cond, proof, arg2)?.first
            }.distinct()
            val matches = modes.mapNotNull { mode ->
                val reached = linkedSetOf<Long>(); val edges = hashMapOf<Long, List<Long>>()
                val todo = ArrayDeque(listOf(body.entry))
                while (todo.isNotEmpty()) {
                    val id = todo.removeFirst(); if (!reached.add(id)) continue
                    val block = body.blocks[id] ?: return@mapNotNull null
                    val branch = block.stmts.filterIsInstance<Stmt.Branch>().lastOrNull()
                    val compare = branch?.let { modeComparison(it.cond, proof, arg2) }
                    val successors = if (compare != null) listOf(if ((mode == compare.first) == compare.second) branch.taken else branch.fallthrough)
                        else block.succ.toList()
                    edges[id] = successors.filter { it in body.blocks }
                    todo.addAll(edges.getValue(id))
                }
                val signals = calls(body).filter { call -> reached.any { id -> call in body.blocks.getValue(id).stmts } &&
                    call.site.target?.let(mapping::getMethodName) == SIGNAL }
                if (signals.size > 1) return@mapNotNull null
                val signal = signals.singleOrNull()
                val inline = if (signal == null && unpark != null && waiter != null) reached.mapNotNull { id ->
                    InlinedMonitorSignal.prove(bodyFlow, body, id, layout, queue, waiter, unpark, abi) { target ->
                        io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isAnySafepoint(mapping.getMethodName(target))
                    }
                }.singleOrNull() else null
                val headSlot = if (signal != null) {
                    val head = signal.site.env[arg0] ?: return@mapNotNull null
                    val (monitor, slot) = proof.decodedSlot(head)?.let(proof::address) ?: return@mapNotNull null
                    if (slot < 4 || slot % 4 != 0L || proof.monitorHubSlot(monitor) != layout.hubMonitorSlot) return@mapNotNull null
                    slot
                } else inline?.headSlot ?: return@mapNotNull null
                for (id in reached) {
                    val block = body.blocks.getValue(id)
                    for (st in block.stmts) when (st) {
                        is Stmt.Store -> if (st !== inline?.store && proof.address(st.target)?.first?.let(TargetAbi::isThreadEntry) != true) return@mapNotNull null
                        is Stmt.Call -> if (st !== signal && st.site !in inline?.calls.orEmpty()) {
                            val name = st.site.target?.let(mapping::getMethodName).orEmpty()
                            if (!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isAnySafepoint(name) &&
                                !(name.startsWith("com.oracle.svm.") && block.stmts.lastOrNull() is Stmt.Terminate && block.succ.isEmpty()))
                                return@mapNotNull null
                        }
                        is Stmt.Intrinsic -> return@mapNotNull null
                        else -> {}
                    }
                }
                // Every normally returning path signals exactly once. Error
                // paths terminate; no other mode or release operation may leak in.
                val states = hashSetOf<Pair<Long, Int>>(); val work = ArrayDeque(listOf(body.entry to 0)); var returned = false
                while (work.isNotEmpty()) {
                    val (id, old) = work.removeFirst(); if (!states.add(id to old)) continue
                    val block = body.blocks.getValue(id)
                    val count = old + if (inline != null) { if (id == inline.entry) 1 else 0 } else block.stmts.count { it === signal }
                    if (count > 1) return@mapNotNull null
                    if (block.stmts.any { it is Stmt.Return }) { if (count != 1) return@mapNotNull null; returned = true }
                    edges[id].orEmpty().forEach { work.add(it to count) }
                }
                if (!returned) return@mapNotNull null
                RuntimeMonitorProfile(layout, enter, exit, partial, mode, headSlot, signalTarget, queue)
            }
            return matches.singleOrNull()
        }

        private fun modeComparison(condition: Expr, proof: MonitorLayout.Proof, modeLoc: Loc = TargetAbi.current().intArg(2)): Pair<Int, Boolean>? {
            val cond = proof.root(condition) as? Expr.Cond ?: return null
            if (cond.cc !in setOf(Cc.E, Cc.NE)) return null
            val flags = proof.root(cond.flags) as? Expr.Flags ?: return null
            if (flags.kind != FlagKind.CMP || flags.operandWidth != 4 ||
                proof.low(flags.a, 4) != Expr.Entry(modeLoc, 8)) return null
            val value = proof.low(flags.b, 4) as? Expr.Const ?: return null
            return value.value.toInt() to (cond.cc == Cc.E)
        }
    }
}
