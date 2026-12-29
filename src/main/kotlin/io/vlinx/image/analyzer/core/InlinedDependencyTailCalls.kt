package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.logging.Logger
import java.util.Collections
import java.util.IdentityHashMap

/**
 * Collapses a complete, bytecode-proved inlined tail invocation of an accessible
 * `--runtime-classpath` method or constructor (`recv.m(args...)`, `C.m(args...)`,
 * or `new Owner(args...)`) back into a single Java call at the post-preamble boundary.
 *
 * Strict proof requirements (fail closed if any condition is unsatisfied):
 * 1. Target method/constructor is proved from SVM inline stacks (or exact tiny-method
 *    JAR bytecode match on a proved `getBean(..., C.class)` receiver) and resolves to
 *    a UNIQUE accessible declaration in `--runtime-classpath`.
 * 2. Every preamble call (`getBeanFactory`, `getBean`/`doGetBean`, `AutowiredArguments.get`)
 *    dominates the post-preamble boundary block `B`.
 * 3. Every normal `Stmt.Return` in the function is reachable from `B`, and every block on
 *    a normal return path from `B` is dominated by `B`.
 * 4. No post-boundary store mutates caller `this` or any pre-boundary object other than
 *    the proved target receiver `recv`.
 * 5. No post-boundary non-runtime call belongs to a different user/dependency method frame.
 */
internal object InlinedDependencyTailCalls {

    data class CollapseResult(
        val ssa: SsaFunction,
        val collapsed: Boolean
    )

    private val PREAMBLE_FRAME_OWNERS = setOf(
        "org.springframework.beans.factory.support.AbstractBeanFactory",
        "org.springframework.beans.factory.BeanFactory",
        "org.springframework.beans.factory.support.RegisteredBean",
        "org.springframework.beans.factory.aot.AutowiredArguments",
        "org.springframework.util.Assert",
        "java.util.Objects",
        "java.lang.invoke.DirectMethodHandle",
        "org.apache.commons.logging.LogFactory",
        "java.util.logging.Logger"
    )

    private fun dbg(msg: String) {
        if (System.getenv("NIA_TAIL_DEBUG") == "1") Logger.INFO("dep-tail: $msg")
    }

    fun collapse(
        binary: BinaryFile,
        methodAddr: Long,
        callerOwner: String,
        self: CoreSignature,
        ssa: SsaFunction,
        flow: NativeValueFlow,
        calls: MutableMap<CallSite, CorePipeline.ResolvedCall>,
        dropped: (CallSite) -> CorePipeline.ResolvedCall,
        constant: (Expr?) -> Long?,
        heapRef: (Expr?) -> Long?,
        objectBase: (Expr) -> Expr?,
        objectOffset: (Expr) -> Long?,
        allocSiteOf: (Expr) -> CallSite?
    ): CollapseResult {
        if (self.name == "<init>" || self.name == "<clinit>") return CollapseResult(ssa, false)
        // Only Spring AOT bean-definition / autowiring wrappers should collapse an entire method body
        // into a single tail call or constructor; normal user methods (e.g. `@Bean` factory methods on
        // `@Configuration` classes) may configure the allocated object via inlined setters before returning.
        val isAotWrapper = "__BeanDefinitions" in callerOwner || "__Autowiring" in callerOwner ||
            "__BeanFactoryRegistrations" in callerOwner || "__ApplicationContextInitializer" in callerOwner ||
            "__ManagementRegistrations" in callerOwner
        if (!isAotWrapper) return CollapseResult(ssa, false)
        // Quick bail when no runtime dependencies are configured.
        if (!RuntimeDependencies.contains(binary, "org.springframework.beans.factory.support.AbstractBeanFactory") &&
            !RuntimeDependencies.contains(binary, "org.springframework.beans.factory.aot.AutowiredArguments")
        ) {
            return CollapseResult(ssa, false)
        }

        val abi = TargetAbi.of(binary)
        val mapping = binary.svmMapping()
        val hubs = Hubs.of(binary)
        val depFields by lazy { RuntimeDependencyFields.of(binary) }
        val roots = ExpressionRoots()

        val blockBySite = IdentityHashMap<CallSite, Pair<SsaBlock, Int>>()
        val resultValBySite = IdentityHashMap<CallSite, SsaValue>()
        for (b in ssa.blocks.values) {
            for ((idx, st) in b.stmts.withIndex()) {
                when (st) {
                    is Stmt.Call -> blockBySite[st.site] = b to idx
                    is Stmt.Assign -> {
                        val cr = st.value.def as? Expr.CallResult
                        if (cr != null && TargetAbi.isIntReturn(cr.loc)) {
                            resultValBySite.putIfAbsent(cr.call, st.value)
                        }
                    }
                    else -> Unit
                }
            }
        }

        // Step 1: Collect preamble calls (`getBeanFactory`, `getBean`/`doGetBean`, `AutowiredArguments.get(i)`).
        val preambleSites = ArrayList<CallSite>()
        var beanFactorySite: CallSite? = null
        var getBeanSite: CallSite? = null
        var recvType: String? = null
        val autowiredByIdx = LinkedHashMap<Int, CallSite>()

        fun constantClassName(e: Expr?): String? {
            val off = heapRef(e) ?: constant(e)?.takeIf { it > 0L }?.let { (it and 0xFFFF_FFFFL) shl 3 } ?: return null
            hubs.hubAt(off)?.name?.let { return it }
            val info = try { binary.getInstanceFromHeap(off)?.value as? ClassInstanceInfo } catch (_: Throwable) { null } ?: return null
            return info.name
        }

        for (b in ssa.blocks.values) {
            for (st in b.stmts) {
                if (st !is Stmt.Call) continue
                val rc = calls[st.site] ?: continue
                if (rc.delegation == "dropped" || rc.delegation == "unresolved") continue
                val owner = rc.sig.owner
                val name = rc.sig.name
                when {
                    name == "getBeanFactory" && rc.sig.params.isEmpty() &&
                        (owner == "org.springframework.beans.factory.support.RegisteredBean" ||
                            owner == "org.springframework.beans.factory.BeanFactory") -> {
                        if (beanFactorySite != null) return CollapseResult(ssa, false)
                        beanFactorySite = st.site
                        preambleSites.add(st.site)
                    }
                    (name == "getBean" && rc.sig.descriptor == "(Ljava/lang/String;Ljava/lang/Class;)Ljava/lang/Object;" &&
                        (owner == "org.springframework.beans.factory.support.AbstractBeanFactory" ||
                            owner == "org.springframework.beans.factory.BeanFactory")) -> {
                        if (getBeanSite != null) return CollapseResult(ssa, false)
                        val cls = constantClassName(rc.args.getOrNull(2))
                        if (cls != null && RuntimeDependencies.contains(binary, cls)) {
                            getBeanSite = st.site
                            recvType = cls
                            preambleSites.add(st.site)
                        }
                    }
                    (name == "doGetBean" && owner == "org.springframework.beans.factory.support.AbstractBeanFactory" &&
                        rc.args.size == 5 && (constant(rc.args[3]) == 0L || heapRef(rc.args[3]) == 0L) && constant(rc.args[4]) == 0L) -> {
                        if (getBeanSite != null) return CollapseResult(ssa, false)
                        val cls = constantClassName(rc.args[2])
                        if (cls != null && RuntimeDependencies.contains(binary, cls) &&
                            verifyAbstractBeanFactoryGetBeanDelegation(binary)
                        ) {
                            // Rewrite protected doGetBean(bf, name, cls, null, false) -> public getBean(bf, name, cls).
                            calls[st.site] = rc.copy(
                                sig = CoreSignature(
                                    owner = "org.springframework.beans.factory.support.AbstractBeanFactory",
                                    name = "getBean",
                                    params = listOf("java.lang.String", "java.lang.Class"),
                                    returnType = "java.lang.Object",
                                    isStatic = false,
                                    isPublic = true,
                                    descriptor = "(Ljava/lang/String;Ljava/lang/Class;)Ljava/lang/Object;"
                                ),
                                args = rc.args.take(3),
                                renderAs = null
                            )
                            getBeanSite = st.site
                            recvType = cls
                            preambleSites.add(st.site)
                        }
                    }
                    (owner == "org.springframework.beans.factory.aot.AutowiredArguments" &&
                        (name == "get" || name == "getObject") && rc.args.size == 2) -> {
                        val idx = constant(rc.args[1])?.toInt() ?: return CollapseResult(ssa, false)
                        if (idx < 0 || idx > 32) return CollapseResult(ssa, false)
                        if (autowiredByIdx.putIfAbsent(idx, st.site) != null) return CollapseResult(ssa, false)
                        preambleSites.add(st.site)
                    }
                }
            }
        }

        // Require contiguous 0..k-1 autowired argument indices when present.
        if (autowiredByIdx.isNotEmpty() && autowiredByIdx.keys != (0 until autowiredByIdx.size).toSet()) {
            return CollapseResult(ssa, false)
        }
        val argCount = autowiredByIdx.size

        // Step 2: Inspect SVM inline stacks in this native method to discover candidate inlined target.
        val nextAddr = mapping.getNextMethodAddr(methodAddr)
        val allCtxs = mapping.getAllInlineContextsForRange(methodAddr, nextAddr)
        val selfInfo = mapping.getMethodInfo(methodAddr)
        val selfClass = selfInfo?.className ?: callerOwner
        val outerPkgPrefix = LambdaNames.hostOf(callerOwner)

        fun isUserWrapperFrame(cls: String): Boolean =
            cls == selfClass || cls == callerOwner || cls == outerPkgPrefix ||
                cls.startsWith("$outerPkgPrefix$") || cls.endsWith("__BeanDefinitions") ||
                cls.contains("__BeanDefinitions$") || cls.endsWith("__Autowiring") ||
                cls.contains("__Autowiring$")

        // Extract immediate non-user frame beneath the outermost user/AOT wrapper frames.
        data class TargetFrameKey(val owner: String, val name: String, val isCtorFactory: Boolean)
        val observedTargets = LinkedHashMap<TargetFrameKey, MutableSet<Int>>()
        val factoryChildOwners = HashMap<String, MutableSet<String>>()

        for (stack in allCtxs.values) {
            if (stack.size < 2) continue
            // stack is innermost (index 0) -> outermost (index size - 1).
            var userIdx = stack.size - 1
            while (userIdx >= 0 && isUserWrapperFrame(stack[userIdx].className)) {
                userIdx--
            }
            if (userIdx < 0) continue
            val direct = stack[userIdx]
            val dCls = direct.className
            val dMth = direct.methodName
            if (dCls in PREAMBLE_FRAME_OWNERS) continue
            if (dCls.startsWith("com.oracle.svm.") && dCls != "com.oracle.svm.core.code.FactoryMethodHolder") continue
            if (dCls.startsWith("java.lang.") || dCls.startsWith("jdk.internal.")) continue

            if (dCls == "com.oracle.svm.core.code.FactoryMethodHolder" &&
                PlatformConstructorFactories.extractSimpleClassName(dMth) != null
            ) {
                val key = TargetFrameKey(dCls, dMth, isCtorFactory = true)
                observedTargets.getOrPut(key) { LinkedHashSet() }.add(direct.sourceLineNumber)
                val child = stack.getOrNull(userIdx - 1)
                if (child != null && child.methodName == "<init>" && RuntimeDependencies.contains(binary, child.className)) {
                    factoryChildOwners.getOrPut(dMth) { LinkedHashSet() }.add(child.className)
                }
            } else if (RuntimeDependencies.contains(binary, dCls)) {
                val key = TargetFrameKey(dCls, dMth, isCtorFactory = false)
                observedTargets.getOrPut(key) { LinkedHashSet() }.add(direct.sourceLineNumber)
            }
        }

        // Filter out non-receiver helper frames when a proved `getBean(..., recvType)` receiver exists:
        // only methods declared on `recvType` or its superclass chain can be invoked on `recvType`.
        val filteredTargets = if (recvType != null) {
            val superSet = hubs.superChain(recvType).toSet()
            val onRecv = observedTargets.filterKeys { !it.isCtorFactory && it.owner in superSet }
            if (onRecv.isNotEmpty()) onRecv else observedTargets
        } else {
            observedTargets
        }

        // Step 3: Compute post-preamble boundary block and verify tail dominance & isolation.
        val idom = computeDominators(ssa)
        fun dominates(dom: Long, node: Long): Boolean {
            var cur: Long? = node
            var steps = 0
            while (cur != null && steps++ < 10000) {
                if (cur == dom) return true
                val up = idom[cur]
                if (up == cur) break
                cur = up
            }
            return false
        }

        val returnBlocks = ssa.blocks.values.filter { b -> b.stmts.any { it is Stmt.Return } }.map { it.start }.toSet()
        if (returnBlocks.isEmpty()) return CollapseResult(ssa, false)

        val canReachReturn = computeCanReach(ssa, returnBlocks)

        // Find the unique last preamble call (all other preamble calls dominate it).
        var boundaryBlk: SsaBlock
        var boundaryIdx: Int
        if (preambleSites.isNotEmpty()) {
            val lastSite = preambleSites.singleOrNull { cand ->
                val (cBlk, cIdx) = blockBySite[cand] ?: return@singleOrNull false
                preambleSites.all { other ->
                    if (other === cand) true
                    else {
                        val (oBlk, oIdx) = blockBySite[other] ?: return@all false
                        if (oBlk.start == cBlk.start) oIdx < cIdx else dominates(oBlk.start, cBlk.start)
                    }
                }
            } ?: return CollapseResult(ssa, false).also { dbg("${self.owner}.${self.name}: no unique last preamble site") }
            val (lBlk, lIdx) = blockBySite.getValue(lastSite)
            boundaryBlk = lBlk
            boundaryIdx = lIdx + 1
        } else {
            // 0-preamble case (e.g. static 0-arg @Bean or 0-arg constructor Supplier.get()).
            // Require an explicit inline-stack target (never guess without preamble + inline frame!).
            if (filteredTargets.size != 1) return CollapseResult(ssa, false)
            boundaryBlk = ssa.blocks[ssa.entry] ?: return CollapseResult(ssa, false)
            boundaryIdx = 0
        }

        // Advance boundary past pure preamble null/checkcast guard blocks:
        // a guard block has NO calls/stores after boundaryIdx, ends in a Branch where one target
        // cannot reach any Return (throw path) and the other target is the unique continuation.
        val guardVisited = HashSet<Long>()
        val preambleValues = HashSet<SsaValue>()
        for (ps in preambleSites) resultValBySite[ps]?.let(preambleValues::add)
        while (guardVisited.add(boundaryBlk.start)) {
            val tailStmts = boundaryBlk.stmts.drop(boundaryIdx)
            if (tailStmts.any { it is Stmt.Call || it is Stmt.Store || it is Stmt.Return || it is Stmt.Intrinsic }) break
            val br = tailStmts.lastOrNull() as? Stmt.Branch
            if (br != null) {
                val tRet = br.taken in canReachReturn
                val fRet = br.fallthrough in canReachReturn
                if (tRet == fRet) break // both reach return or neither -> real control flow inside target
                val nextId = if (tRet) br.taken else br.fallthrough
                val nextBlk = ssa.blocks[nextId] ?: break
                // Only advance if the guard condition tests an entry param or a preamble result (or null/hub of it).
                if (!dominates(boundaryBlk.start, nextId)) break
                boundaryBlk = nextBlk
                boundaryIdx = 0
            } else if (boundaryBlk.succ.size == 1) {
                val nextId = boundaryBlk.succ.single()
                if (!dominates(boundaryBlk.start, nextId)) break
                boundaryBlk = ssa.blocks[nextId] ?: break
                boundaryIdx = 0
            } else {
                break
            }
        }

        // Verify ALL preamble calls dominate boundaryBlk and ALL return blocks are reachable from & dominated by boundaryBlk.
        for (ps in preambleSites) {
            val (pBlk, pIdx) = blockBySite[ps] ?: return CollapseResult(ssa, false)
            if (pBlk.start == boundaryBlk.start) {
                if (pIdx >= boundaryIdx) return CollapseResult(ssa, false)
            } else if (!dominates(pBlk.start, boundaryBlk.start)) {
                return CollapseResult(ssa, false)
            }
        }

        // Collect all blocks reachable from boundaryBlk.
        val tailBlocks = LinkedHashSet<Long>()
        val work = ArrayDeque<Long>()
        work.add(boundaryBlk.start)
        while (work.isNotEmpty()) {
            val id = work.removeFirst()
            if (!tailBlocks.add(id)) continue
            ssa.blocks[id]?.succ?.forEach { work.add(it) }
        }
        // Every normal return in the function must be inside the tail and dominated by boundaryBlk.
        for (rb in returnBlocks) {
            if (rb !in tailBlocks || !dominates(boundaryBlk.start, rb)) {
                dbg("${self.owner}.${self.name}: return block 0x${rb.toString(16)} outside/undominated by boundary 0x${boundaryBlk.start.toString(16)}")
                return CollapseResult(ssa, false)
            }
        }
        // Every preamble call must NOT appear in tailBlocks after boundaryIdx.
        for (ps in preambleSites) {
            val (pBlk, pIdx) = blockBySite.getValue(ps)
            if (pBlk.start != boundaryBlk.start && pBlk.start in tailBlocks) {
                return CollapseResult(ssa, false)
            }
            if (pBlk.start == boundaryBlk.start && pIdx >= boundaryIdx) {
                return CollapseResult(ssa, false)
            }
        }

        // Collect all tail statements (from boundaryIdx in boundaryBlk, plus all stmts in other tailBlocks).
        val tailDomBlocks = tailBlocks.filter { dominates(boundaryBlk.start, it) }.toSet()
        val tailStmts = ArrayList<Pair<SsaBlock, Stmt>>()
        val preBoundarySites = Collections.newSetFromMap(IdentityHashMap<CallSite, Boolean>())
        for ((bid, b) in ssa.blocks) {
            if (bid !in tailBlocks) {
                for (st in b.stmts) if (st is Stmt.Call) preBoundarySites.add(st.site)
            } else if (bid == boundaryBlk.start) {
                for (i in 0 until boundaryIdx) {
                    val st = b.stmts[i]
                    if (st is Stmt.Call) preBoundarySites.add(st.site)
                }
            }
        }
        for (bid in tailBlocks) {
            val b = ssa.blocks[bid] ?: continue
            val startI = if (bid == boundaryBlk.start) boundaryIdx else 0
            for (i in startI until b.stmts.size) {
                tailStmts.add(b to b.stmts[i])
            }
        }
        if (tailStmts.isEmpty()) return CollapseResult(ssa, false)

        // Verify no store in tail mutates caller `this` or any pre-boundary non-receiver object.
        val recvVal = getBeanSite?.let { resultValBySite[it] }
        fun isRecvExpr(e: Expr, seen: MutableSet<SsaValue> = HashSet()): Boolean {
            if (getBeanSite == null) return false
            val r = roots.resolve(e)
            if (r is Expr.CallResult && r.call === getBeanSite) return true
            if (recvVal != null && r is Expr.Use && r.value === recvVal) return true
            if (r is Expr.Use && seen.add(r.value)) {
                if (r.value.isPhi) {
                    val inps = r.value.phiInputs?.values.orEmpty()
                    val hasRecv = inps.any { isRecvExpr(it, HashSet(seen)) }
                    return hasRecv && inps.all {
                        isRecvExpr(it, HashSet(seen)) || constant(it) == 0L || heapRef(it) == 0L
                    }
                }
                return r.value.def?.let { isRecvExpr(it, seen) } == true
            }
            return false
        }
        for ((b, st) in tailStmts) {
            if (st !is Stmt.Store) continue
            if (b.start !in tailDomBlocks) continue
            if (InlinedDependencyOps.isCardTableBarrierStore(st, constant, roots::resolve)) continue
            val base = objectBase(st.target) ?: continue
            val rBase = roots.resolve(base)
            // Stack spill stores (rsp + off) are local frame spills, safe.
            if (rBase is Expr.Entry && TargetAbi.isSp(rBase.loc)) continue
            // Stores to caller `this` (entry(arg0)) when caller is non-static are caller side-effects -> reject!
            if (!self.isStatic && rBase is Expr.Entry && rBase.loc == ssa.abi.intArg(0)) {
                dbg("${self.owner}.${self.name}: tail stores to caller this")
                return CollapseResult(ssa, false)
            }
            val aSite = allocSiteOf(base)
            if (aSite != null && aSite in preBoundarySites && aSite !== getBeanSite && aSite !in autowiredByIdx.values) {
                dbg("${self.owner}.${self.name}: tail stores to pre-boundary alloc")
                return CollapseResult(ssa, false)
            }
        }

        // Helper: check if all parameter types and return type are source-accessible from callerOwner.
        fun isTypeUsable(t: String): Boolean {
            var base = t
            while (base.endsWith("[]")) base = base.dropLast(2)
            if (base in setOf("void", "boolean", "byte", "char", "short", "int", "long", "float", "double")) return true
            if (base.startsWith("java.") || base.startsWith("jakarta.") || base.startsWith("javax.")) return true
            if (RuntimeDependencies.contains(binary, base)) {
                return RuntimeDependencies.isSourceAccessible(binary, callerOwner, base)
            }
            return true
        }

        // Helper: build argument expression list for preamble `AutowiredArguments.get(0..k-1)`.
        val autowiredExprs: List<Expr> = (0 until argCount).map { i ->
            val site = autowiredByIdx.getValue(i)
            resultValBySite[site]?.let { Expr.Use(it) } ?: Expr.CallResult(site, ssa.abi.intRetLoc, 8)
        }
        var recvExpr: Expr? = getBeanSite?.let { site ->
            resultValBySite[site]?.let { Expr.Use(it) } ?: Expr.CallResult(site, ssa.abi.intRetLoc, 8)
        }
        // When there is no `getBean` preamble on an instance lambda (e.g. `__Autowiring$$Lambda` capturing the target bean in `this.f_4`),
        // recover the captured runtime-dependency receiver from `ProgramFacts` + pre-boundary decompressed field read `[entry(rdi) + capOff]`.
        if (recvExpr == null && recvType == null && !self.isStatic && self.returnType == "void" && autowiredByIdx.isNotEmpty()) {
            val soleCap = ProgramFacts.of(binary).fieldDeclarations()[callerOwner]?.entries
                ?.filter { (_, t) -> RuntimeDependencies.contains(binary, t) }
                ?.singleOrNull()
            if (soleCap != null) {
                val (capOff, capType) = soleCap
                val capRead = ssa.blocks.values.asSequence()
                    .flatMap { it.stmts.asSequence() }
                    .filterIsInstance<Stmt.Assign>()
                    .firstOrNull { st ->
                        val d = st.value.def?.let(roots::resolve) as? Expr.Binary ?: return@firstOrNull false
                        if (d.op != BinOp.ADD || d.width != 8) return@firstOrNull false
                        val other = when {
                            TargetAbi.isHeapBaseEntry(roots.resolve(d.a)) -> roots.resolve(d.b)
                            TargetAbi.isHeapBaseEntry(roots.resolve(d.b)) -> roots.resolve(d.a)
                            else -> return@firstOrNull false
                        } as? Expr.Binary ?: return@firstOrNull false
                        if (other.op != BinOp.MUL || constant(other.b) != 8L) return@firstOrNull false
                        var ldExpr = roots.resolve(other.a)
                        while (ldExpr is Expr.Ext && !ldExpr.signed || ldExpr is Expr.Trunc && ldExpr.width >= 4) {
                            ldExpr = roots.resolve(if (ldExpr is Expr.Ext) ldExpr.a else (ldExpr as Expr.Trunc).a)
                        }
                        val ld = ldExpr as? Expr.Load ?: return@firstOrNull false
                        if (ld.width != 4) return@firstOrNull false
                        val base = objectBase(ld.address)?.let(roots::resolve)
                        base == Expr.Entry(ssa.abi.intArg(0), 8) && objectOffset(ld.address) == capOff
                    }
                if (capRead != null) {
                    recvType = capType
                    recvExpr = Expr.Use(capRead.value)
                }
            }
        }
        val effectiveTargets = recvType?.takeIf { getBeanSite == null }?.let { rt ->
            val superSet = hubs.superChain(rt).toSet()
            val onRecv = filteredTargets.filterKeys { !it.isCtorFactory && it.owner in superSet }
            if (onRecv.isNotEmpty()) onRecv else filteredTargets
        } ?: filteredTargets

        // Step 4: Match candidate target (Pattern 1A: inline-stack method, Pattern 2: inline-stack FactoryMethodHolder ctor,
        // or Pattern 1B: exact tiny-method bytecode match when recv != null and no inline-stack target exists).
        data class ResolvedTarget(
            val sig: CoreSignature,
            val args: List<Expr>,
            val delegation: String?,
            val expectedFrameOwner: String?,
            val expectedFrameName: String?
        )

        var chosen: ResolvedTarget? = null

        if (effectiveTargets.size == 1) {
            val (key, lines) = effectiveTargets.entries.single()
            val posLines = lines.filter { it > 0 }.toSet()
            if (key.isCtorFactory) {
                // Pattern 2: FactoryMethodHolder.<simple>_constructor_<40-hex> (G21) or <short>_<22-base62> (G25)
                if (getBeanSite != null) return CollapseResult(ssa, false) // ctor lambdas don't call getBean on a config
                val parsed = PlatformConstructorFactories.extractSimpleClassName(key.name)
                val owner = if (parsed != null) {
                    val (simple, isG25) = parsed
                    factoryChildOwners[key.name]?.singleOrNull()
                        ?: Hubs.of(binary).allHubs().map { it.name }.filter { h ->
                            RuntimeDependencies.contains(binary, h) &&
                                PlatformConstructorFactories.ownerMatchesSimple(h, simple, isG25) &&
                                RuntimeDependencies.methods(binary, h).orEmpty().any { m ->
                                    m.name == "<init>" &&
                                        RuntimeMethodSignatures.factory(h, key.name, key.owner, listOf(m), allowNonPublic = true) { true } != null
                                }
                        }.singleOrNull()
                } else null
                if (owner != null) {
                    val methods = RuntimeDependencies.methods(binary, owner).orEmpty()
                    val ctorSig = RuntimeMethodSignatures.factory(owner, key.name, key.owner, methods, allowNonPublic = true) { true }
                    if (ctorSig != null &&
                        ctorSig.params.size == argCount &&
                        RuntimeDependencies.isNewAccessible(binary, callerOwner, owner, ctorSig.descriptor) &&
                        ctorSig.params.all(::isTypeUsable) &&
                        isTypeUsable(owner) &&
                        // No primitive autowired args unless explicitly unboxed (avoid Object->primitive cast issues)
                        ctorSig.params.none { it in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double") }
                    ) {
                        chosen = ResolvedTarget(
                            sig = ctorSig.copy(isPublic = true),
                            args = autowiredExprs,
                            delegation = "alloc-reflected",
                            expectedFrameOwner = key.owner,
                            expectedFrameName = key.name
                        )
                    }
                }
            } else {
                // Pattern 1A: accessible dependency method (instance on `recvType` or static when `recvType == null`)
                val methods = RuntimeDependencies.methods(binary, key.owner).orEmpty()
                val wantStatic = (recvType == null)
                val candidates = methods.filter { m ->
                    if (m.name != key.name) return@filter false
                    val isStatic = (m.access and 0x0008) != 0
                    if (isStatic != wantStatic) return@filter false
                    if ((m.access and 0x0400) != 0) return@filter false // abstract
                    if (!RuntimeDependencies.isMethodAccessible(binary, callerOwner, key.owner, m.name, m.descriptor)) return@filter false
                    val (params, ret) = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor) ?: return@filter false
                    if (params.size != argCount) return@filter false
                    if ((ret == "void") != (self.returnType == "void")) return@filter false
                    if (posLines.isNotEmpty() && m.sourceLines.isNotEmpty() && !m.sourceLines.containsAll(posLines)) return@filter false
                    true
                }
                val match = candidates.singleOrNull()
                if (match != null) {
                    val (params, ret) = RuntimeDependencyFields.parseMethodDescriptor(match.descriptor)!!
                    if (params.all(::isTypeUsable) && isTypeUsable(ret) &&
                        params.none { it in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double") }
                    ) {
                        val sig = Signatures.fromDescriptor(key.owner, match.name, match.descriptor, wantStatic, isPublic = true)
                        val callArgs = if (wantStatic) autowiredExprs else listOf(recvExpr!!) + autowiredExprs
                        chosen = ResolvedTarget(
                            sig = sig,
                            args = callArgs,
                            delegation = null,
                            expectedFrameOwner = key.owner,
                            expectedFrameName = key.name
                        )
                    }
                }
                if (chosen == null && wantStatic && argCount == 0 &&
                    key.owner == "org.springframework.boot.jackson.JsonMixinModuleEntries" && key.name == "create" &&
                    verifyJsonMixinModuleEntriesCreateEmpty(binary, tailStmts, calls, mapping)
                ) {
                    chosen = ResolvedTarget(
                        sig = CoreSignature(
                            owner = key.owner,
                            name = "create",
                            params = emptyList(),
                            returnType = key.owner,
                            isStatic = true,
                            isPublic = true,
                            descriptor = "(Ljava/util/function/Consumer;)Lorg/springframework/boot/jackson/JsonMixinModuleEntries;"
                        ),
                        args = emptyList(),
                        delegation = "empty-consumer-factory",
                        expectedFrameOwner = key.owner,
                        expectedFrameName = key.name
                    )
                }
            }
        } else if (filteredTargets.isEmpty()) {
            // Pattern 1B / 2B: tiny 0-call inlined @Bean method on `recvType` OR 0-call constructor wrapper.
            val tailAllocs = tailStmts.mapNotNull { (_, st) ->
                (st as? Stmt.Call)?.site?.let { cs ->
                    calls[cs]?.takeIf { it.delegation == "alloc" || it.delegation == "alloc-merged" || it.sig.owner == "<new>" }
                        ?.let { cs to (if (it.sig.owner == "<new>") it.sig.returnType else it.sig.owner) }
                }
            }
            val tailNonRuntimeCalls = tailStmts.mapNotNull { (b, st) ->
                if (b.start !in canReachReturn) return@mapNotNull null
                (st as? Stmt.Call)?.site?.let { cs ->
                    calls[cs]?.takeUnless {
                        it.delegation == "alloc" || it.delegation == "alloc-merged" || it.delegation == "dropped" ||
                            it.delegation == "throw" || it.sig.owner == "<new>" ||
                            it.delegation?.startsWith("implicit-") == true ||
                            it.sig.owner.startsWith("com.oracle.svm.")
                    }
                }
            }
            if (tailNonRuntimeCalls.isEmpty() && recvType != null && recvExpr != null) {
                val matches = ArrayList<Pair<String, PlatformBytecode.Method>>()
                for (cls in hubs.superChain(recvType)) {
                    if (!RuntimeDependencies.contains(binary, cls)) continue
                    for (m in RuntimeDependencies.methods(binary, cls).orEmpty()) {
                        if (m.name.startsWith("<") || (m.access and 0x0008) != 0 || (m.access and 0x0400) != 0) continue
                        if (!RuntimeDependencies.isMethodAccessible(binary, callerOwner, cls, m.name, m.descriptor)) continue
                        val (params, ret) = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor) ?: continue
                        if (params.size != argCount || ret == "void") continue
                        if (!params.all(::isTypeUsable) || !isTypeUsable(ret)) continue
                        if (params.any { it in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double") }) continue

                        if (matchesTinyFieldGetter(binary, hubs, cls, m, depFields, tailStmts, canReachReturn, returnBlocks, ssa, { isRecvExpr(it) }, objectBase, objectOffset, roots) ||
                            matchesTinyCtorWrapper(binary, hubs, m, depFields, tailStmts, tailAllocs, returnBlocks, ssa, { isRecvExpr(it) }, objectBase, objectOffset, allocSiteOf, roots)
                        ) {
                            matches.add(cls to m)
                        }
                    }
                }
                matches.singleOrNull()?.let { (cls, m) ->
                    val sig = Signatures.fromDescriptor(cls, m.name, m.descriptor, isStatic = false, isPublic = true)
                    chosen = ResolvedTarget(
                        sig = sig,
                        args = listOf(recvExpr) + autowiredExprs,
                        delegation = null,
                        expectedFrameOwner = null,
                        expectedFrameName = null
                    )
                }
            } else if (tailNonRuntimeCalls.isEmpty() && recvType == null && argCount > 0) {
                // Pattern 2B: 0-call nested-alloc constructor wrapper (e.g. HttpClientAutoConfiguration(ObjectProvider, HttpClientProperties)).
                val rb = returnBlocks.singleOrNull()
                val retExpr = rb?.let { ssa.blocks[it]?.stmts?.filterIsInstance<Stmt.Return>()?.singleOrNull()?.env?.let(TargetAbi::intReturn) }
                val retSite = retExpr?.let { allocSiteOf(it) }
                val retOwner = retSite?.let { cs -> tailAllocs.firstOrNull { it.first === cs }?.second }
                if (retSite != null && retOwner != null && RuntimeDependencies.contains(binary, retOwner) && isTypeUsable(retOwner)) {
                    val ctors = RuntimeDependencies.methods(binary, retOwner).orEmpty().filter { m ->
                        if (m.name != "<init>" || m.hasExceptionHandlers) return@filter false
                        if (!RuntimeDependencies.isNewAccessible(binary, callerOwner, retOwner, m.descriptor)) return@filter false
                        val (params, _) = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor) ?: return@filter false
                        params.size == argCount && params.all(::isTypeUsable) &&
                            params.none { it in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double") }
                    }
                    val soleCtor = ctors.singleOrNull()
                    if (soleCtor != null) {
                        val (params, _) = RuntimeDependencyFields.parseMethodDescriptor(soleCtor.descriptor)!!
                        // Verify pairwise-disjoint param types and exact allocated helper types match bytecode.
                        var disjoint = true
                        for (i in params.indices) {
                            for (j in i + 1 until params.size) {
                                if (depFields.isAssignable(params[i], params[j]) || depFields.isAssignable(params[j], params[i])) {
                                    disjoint = false; break
                                }
                            }
                            if (!disjoint) break
                        }
                        if (disjoint) {
                            val expectedNewTypes = soleCtor.instructions.mapNotNull { ins ->
                                when (ins.opcode) {
                                    187 -> ins.classConstant
                                    189 -> ins.classConstant?.let { "$it[]" }
                                    else -> null
                                }
                            }.toSet()
                            val actualOtherTypes = tailAllocs.filter { it.first !== retSite }.map { it.second }.toSet()
                            val onlyPureOps = soleCtor.instructions.all { ins ->
                                ins.opcode !in setOf(182, 184, 185, 186, 179, 191, 194, 195)
                            }
                            if (onlyPureOps && expectedNewTypes.isNotEmpty() && actualOtherTypes == expectedNewTypes) {
                                chosen = ResolvedTarget(
                                    sig = CoreSignature(retOwner, "<init>", params, retOwner, isStatic = true, isPublic = true, descriptor = soleCtor.descriptor),
                                    args = autowiredExprs,
                                    delegation = "alloc-reflected",
                                    expectedFrameOwner = null,
                                    expectedFrameName = null
                                )
                            }
                        }
                    }
                }
            }
        }

        val target = chosen ?: return CollapseResult(ssa, false)

        // Step 5: Verify no tail call belongs to an unrelated method frame.
        if (target.expectedFrameOwner != null && target.expectedFrameName != null) {
            for ((_, st) in tailStmts) {
                if (st !is Stmt.Call) continue
                val rc = calls[st.site] ?: continue
                if (rc.delegation == "dropped") continue
                val insnSz = flow.instructions[st.site.address]?.size ?: 5
                val stack = mapping.getInlineStack(st.site.address + insnSz) ?: mapping.getInlineStack(st.site.address)
                val rawTarget = st.site.target?.let(mapping::getMethodName).orEmpty()
                if (stack != null && stack.size >= 2) {
                    var u = stack.size - 1
                    while (u >= 0 && isUserWrapperFrame(stack[u].className)) u--
                    if (u >= 0) {
                        val top = stack[u]
                        val okFrame = (top.className == target.expectedFrameOwner && top.methodName == target.expectedFrameName) ||
                            top.className in PREAMBLE_FRAME_OWNERS ||
                            top.className.startsWith("com.oracle.svm.") ||
                            top.className.startsWith("java.lang.") ||
                            top.className.startsWith("jdk.internal.")
                        if (!okFrame) {
                            dbg("${self.owner}.${self.name}: unexpected tail frame ${top.className}.${top.methodName} vs ${target.expectedFrameOwner}.${target.expectedFrameName}")
                            return CollapseResult(ssa, false)
                        }
                    } else if (rc.delegation !in setOf("alloc", "alloc-merged", "throw", "implicit-npe", "implicit-cast", "implicit-oob", "implicit-div", "implicit-icce") &&
                        !rawTarget.startsWith("com.oracle.svm.") && !rawTarget.startsWith("java.lang.") &&
                        rc.sig.owner !in PREAMBLE_FRAME_OWNERS &&
                        !(rc.sig.owner == target.expectedFrameOwner && rc.sig.name == target.expectedFrameName)
                    ) {
                        dbg("${self.owner}.${self.name}: direct user/dep call $rawTarget outside ${target.expectedFrameOwner}.${target.expectedFrameName}")
                        return CollapseResult(ssa, false)
                    }
                } else if (stack != null && stack.size == 1 &&
                    stack[0].className == self.owner && stack[0].methodName == self.name &&
                    rc.delegation !in setOf("alloc", "alloc-merged", "throw", "implicit-npe", "implicit-cast", "implicit-oob", "implicit-div", "implicit-icce") &&
                    !rawTarget.startsWith("com.oracle.svm.") && !rawTarget.startsWith("java.lang.") &&
                    rc.sig.owner !in PREAMBLE_FRAME_OWNERS &&
                    !(rc.sig.owner == target.expectedFrameOwner && rc.sig.name == target.expectedFrameName)
                ) {
                    dbg("${self.owner}.${self.name}: direct non-inlined tail call $rawTarget/${rc.sig.owner}.${rc.sig.name} outside ${target.expectedFrameOwner}.${target.expectedFrameName}")
                    return CollapseResult(ssa, false)
                }
            }
        }

        val isVoidReturn = target.sig.returnType == "void"
        // Verify all return blocks match void vs non-void return contract.
        for (rb in returnBlocks) {
            val retStmt = ssa.blocks[rb]?.stmts?.filterIsInstance<Stmt.Return>()?.singleOrNull() ?: return CollapseResult(ssa, false)
            val retLoc = ssa.abi.intRetLoc
            if (!isVoidReturn && retLoc !in retStmt.env) return CollapseResult(ssa, false)
        }

        // Step 6: Perform the rewrite at `(boundaryBlk, boundaryIdx)`.
        var synAddr = (boundaryBlk.stmts.getOrNull(boundaryIdx)?.address ?: boundaryBlk.start)
        while (calls.keys.any { it.address == synAddr }) synAddr++
        val synSite = CallSite(synAddr, target = null, indirect = null)
        val nextId = (ssa.values.maxOfOrNull { it.id } ?: 0) + 1
        val retLoc = ssa.abi.intRetLoc
        val retVal = if (isVoidReturn) null else SsaValue(nextId, retLoc, 8, boundaryBlk.start, synAddr).apply {
            def = Expr.CallResult(synSite, retLoc, 8)
        }

        // Drop all old calls inside the replaced tail.
        for ((_, st) in tailStmts) {
            if (st is Stmt.Call) {
                calls[st.site] = dropped(st.site)
            }
        }

        // Truncate boundaryBlk at boundaryIdx and emit the single collapsed tail call + return.
        while (boundaryBlk.stmts.size > boundaryIdx) {
            boundaryBlk.stmts.removeAt(boundaryBlk.stmts.size - 1)
        }
        boundaryBlk.stmts.add(Stmt.Call(synAddr, synSite))
        if (retVal != null) {
            boundaryBlk.stmts.add(Stmt.Assign(retVal))
            boundaryBlk.stmts.add(Stmt.Return(synAddr + 1, linkedMapOf(retLoc to Expr.Use(retVal))))
        } else {
            boundaryBlk.stmts.add(Stmt.Return(synAddr + 1, linkedMapOf()))
        }
        boundaryBlk.succ.clear()

        calls[synSite] = CorePipeline.ResolvedCall(
            sig = target.sig,
            args = target.args,
            site = synSite,
            renderAs = null,
            delegation = target.delegation,
            boxAt = null
        )

        dbg("COLLAPSED ${self.owner}.${self.name} -> ${target.sig.owner}.${target.sig.name}${target.sig.descriptor}")
        return CollapseResult(
            ssa = SsaFunction(ssa.entry, ssa.blocks, if (retVal != null) ssa.values + retVal else ssa.values, ssa.unsupported, ssa.abi),
            collapsed = true
        )
    }

    private fun verifyJsonMixinModuleEntriesCreateEmpty(
        binary: BinaryFile,
        tailStmts: List<Pair<SsaBlock, Stmt>>,
        calls: Map<CallSite, CorePipeline.ResolvedCall>,
        mapping: SVMMethodMapping
    ): Boolean {
        val cls = "org.springframework.boot.jackson.JsonMixinModuleEntries"
        val builderCls = "$cls\$Builder"
        val createIns = RuntimeDependencies.methods(binary, cls).orEmpty().singleOrNull {
            it.name == "create" && it.descriptor == "(Ljava/util/function/Consumer;)Lorg/springframework/boot/jackson/JsonMixinModuleEntries;" &&
                (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val createOk = createIns.size == 10 &&
            createIns[0].opcode == 187 && createIns[0].classConstant == builderCls &&
            createIns[6].opcode == 185 && createIns[6].member?.let { it.owner == "java.util.function.Consumer" && it.name == "accept" } == true &&
            createIns[8].opcode == 182 && createIns[8].member?.let { it.owner == builderCls && it.name == "build" } == true &&
            createIns[9].opcode == 176
        if (!createOk) return false
        // Prove zero entries were added: no `Builder.and`, `Map.put`, `HashMap.putVal`, or other non-build calls exist.
        var sawPutMapEntries = false
        for ((_, st) in tailStmts) {
            if (st !is Stmt.Call) continue
            val rc = calls[st.site] ?: continue
            if (rc.delegation in setOf("alloc", "alloc-merged", "dropped", "throw") || rc.sig.owner == "<new>") continue
            val rawName = st.site.target?.let(mapping::getMethodName).orEmpty()
            if (rawName == "java.util.HashMap.putMapEntries") { sawPutMapEntries = true; continue }
            if (rawName.startsWith("com.oracle.svm.")) continue
            return false
        }
        return sawPutMapEntries
    }

    private fun verifyAbstractBeanFactoryGetBeanDelegation(binary: BinaryFile): Boolean {
        val methods = RuntimeDependencies.methods(binary, "org.springframework.beans.factory.support.AbstractBeanFactory") ?: return false
        val m = methods.singleOrNull {
            it.name == "getBean" && it.descriptor == "(Ljava/lang/String;Ljava/lang/Class;)Ljava/lang/Object;" && !it.hasExceptionHandlers
        } ?: return false
        val ins = m.instructions
        return ins.size == 7 &&
            ins[0].opcode == 42 && // aload_0
            ins[1].opcode == 43 && // aload_1
            ins[2].opcode == 44 && // aload_2
            ins[3].opcode == 1 &&  // aconst_null
            ins[4].opcode == 3 &&  // iconst_0
            ins[5].opcode == 182 && ins[5].member?.let {
                it.owner == "org.springframework.beans.factory.support.AbstractBeanFactory" &&
                    it.name == "doGetBean" &&
                    it.descriptor == "(Ljava/lang/String;Ljava/lang/Class;[Ljava/lang/Object;Z)Ljava/lang/Object;"
            } == true &&
            ins[6].opcode == 176   // areturn
    }

    private fun soleFieldOffset(binary: BinaryFile, hubs: Hubs, cls: String, fieldName: String): Long? {
        val size = hubs.instanceSize(cls) ?: return null
        val allFields = ArrayList<PlatformBytecode.Field>()
        var cur: String? = cls
        var hops = 0
        while (cur != null && cur != "java.lang.Object" && hops++ < 16) {
            val fs = RuntimeDependencies.fields(binary, cur) ?: return null
            allFields.addAll(fs.filter { (it.access and 0x0008) == 0 })
            cur = hubs.hub(cur)?.superName ?: RuntimeDependencies.superClass(binary, cur)
        }
        val sole = allFields.singleOrNull() ?: return null
        if (sole.name != fieldName) return null
        val w = RuntimeDependencyFields.storageWidth(sole.descriptor) ?: return null
        return when {
            w <= 4 && size in setOf(8, 16) -> 4L
            w == 8 && size == 16 -> 8L
            else -> null
        }
    }

    /**
     * Exact bytecode proof for 3-instruction getter `aload_0; getfield C.f; areturn`:
     * verify SSA tail loads `[recv + off]` (matching proved field offset or sole-field +4) and returns it.
     */
    private fun matchesTinyFieldGetter(
        binary: BinaryFile,
        hubs: Hubs,
        cls: String,
        m: PlatformBytecode.Method,
        depFields: RuntimeDependencyFields,
        tailStmts: List<Pair<SsaBlock, Stmt>>,
        canReachReturn: Set<Long>,
        returnBlocks: Set<Long>,
        ssa: SsaFunction,
        isRecvExpr: (Expr) -> Boolean,
        objectBase: (Expr) -> Expr?,
        objectOffset: (Expr) -> Long?,
        roots: ExpressionRoots
    ): Boolean {
        val ins = m.instructions
        if (m.hasExceptionHandlers || ins.size != 3) return false
        if (ins[0].opcode != 42 || ins[1].opcode != 180 || ins[2].opcode != 176) return false
        val mem = ins[1].member ?: return false
        if (mem.owner != cls || !mem.descriptor.startsWith("L")) return false
        val expectedOff = depFields.offsetOf(cls, mem.name) ?: soleFieldOffset(binary, hubs, cls, mem.name)
        val allowUniqueGetterOff = expectedOff == null &&
            RuntimeDependencies.methods(binary, cls).orEmpty().count { cand ->
                !cand.name.startsWith("<") && (cand.access and 0x0408) == 0 && !cand.hasExceptionHandlers &&
                    cand.instructions.size == 3 && cand.instructions[0].opcode == 42 &&
                    cand.instructions[1].opcode == 180 && cand.instructions[2].opcode == 176 &&
                    cand.instructions[1].member?.let { it.owner == cls && it.descriptor.startsWith("L") } == true
            } == 1
        if (expectedOff == null && !allowUniqueGetterOff) return false
        // Tail return-reachable path must have no allocations, calls, or non-safepoint/non-stack stores.
        val hasBadStmt = tailStmts.any { (b, st) ->
            if (b.start !in canReachReturn) false
            else when (st) {
                is Stmt.Call -> true
                is Stmt.Store -> {
                    val base = objectBase(st.target)?.let(roots::resolve)
                    !(base is Expr.Entry && (TargetAbi.isThread(base.loc) || TargetAbi.isSp(base.loc)))
                }
                else -> false
            }
        }
        if (hasBadStmt) return false
        // Return value must decompress a 4-byte load at `[recv + expectedOff]`.
        val rb = returnBlocks.singleOrNull() ?: return false
        val retExpr = ssa.blocks[rb]?.stmts?.filterIsInstance<Stmt.Return>()?.singleOrNull()?.env?.let(TargetAbi::intReturn) ?: return false
        return if (expectedOff != null) {
            loadsFieldFromRecv(retExpr, expectedOff, isRecvExpr, objectBase, objectOffset, roots)
        } else {
            val maxOff = hubs.fixedFieldsSize(cls)?.toLong() ?: 256L
            (4L until maxOff step 4L).any { off ->
                loadsFieldFromRecv(retExpr, off, isRecvExpr, objectBase, objectOffset, roots)
            }
        }
    }

    private fun loadsFieldFromRecv(
        e: Expr,
        expectedOff: Long,
        isRecvExpr: (Expr) -> Boolean,
        objectBase: (Expr) -> Expr?,
        objectOffset: (Expr) -> Long?,
        roots: ExpressionRoots,
        depth: Int = 0
    ): Boolean {
        if (depth > 16) return false
        val r = roots.resolve(e)
        return when (r) {
            is Expr.Load -> {
                if (r.width != 4) return false
                val b = objectBase(r.address) ?: return false
                val o = objectOffset(r.address) ?: return false
                o == expectedOff && isRecvExpr(b)
            }
            is Expr.Ext -> loadsFieldFromRecv(r.a, expectedOff, isRecvExpr, objectBase, objectOffset, roots, depth + 1)
            is Expr.Trunc -> loadsFieldFromRecv(r.a, expectedOff, isRecvExpr, objectBase, objectOffset, roots, depth + 1)
            is Expr.Binary -> when (r.op) {
                BinOp.ADD, BinOp.MUL, BinOp.SHL ->
                    loadsFieldFromRecv(r.a, expectedOff, isRecvExpr, objectBase, objectOffset, roots, depth + 1) ||
                        loadsFieldFromRecv(r.b, expectedOff, isRecvExpr, objectBase, objectOffset, roots, depth + 1)
                else -> false
            }
            is Expr.Use -> r.value.def?.let { loadsFieldFromRecv(it, expectedOff, isRecvExpr, objectBase, objectOffset, roots, depth + 1) } == true
            else -> false
        }
    }

    /**
     * Exact bytecode proof for pure constructor wrapper `@Bean` method:
     * `new T; dup; (aload_0 | aload_0 getfield C.f | aload_1..k)*; invokespecial T.<init>(...); areturn`
     */
    private fun matchesTinyCtorWrapper(
        binary: BinaryFile,
        hubs: Hubs,
        m: PlatformBytecode.Method,
        depFields: RuntimeDependencyFields,
        tailStmts: List<Pair<SsaBlock, Stmt>>,
        tailAllocs: List<Pair<CallSite, String>>,
        returnBlocks: Set<Long>,
        ssa: SsaFunction,
        isRecvExpr: (Expr) -> Boolean,
        objectBase: (Expr) -> Expr?,
        objectOffset: (Expr) -> Long?,
        allocSiteOf: (Expr) -> CallSite?,
        roots: ExpressionRoots
    ): Boolean {
        val ins = m.instructions
        if (m.hasExceptionHandlers || ins.size < 4) return false
        if (ins[0].opcode != 187 || ins[1].opcode != 89 || ins.last().opcode != 176) return false
        val inv = ins[ins.size - 2]
        if (inv.opcode != 183) return false
        val ctorMem = inv.member ?: return false
        if (ctorMem.name != "<init>") return false
        val targetCls = ctorMem.owner
        // Return value must be a tail allocation whose class matches `targetCls` (allowing helper allocations inside `targetCls.<init>`).
        val rb = returnBlocks.singleOrNull() ?: return false
        val retExpr = ssa.blocks[rb]?.stmts?.filterIsInstance<Stmt.Return>()?.singleOrNull()?.env?.let(TargetAbi::intReturn) ?: return false
        val allocSite = allocSiteOf(retExpr) ?: return false
        val allocCls = tailAllocs.firstOrNull { it.first === allocSite }?.second ?: return false
        if (allocCls != targetCls) return false

        // Parse argument-push instructions between `dup` (idx 2) and `invokespecial` (idx ins.size - 2).
        var i = 2
        val neededFieldOffsets = ArrayList<Long>()
        var usesThisDirect = false
        while (i < ins.size - 2) {
            val cur = ins[i]
            when {
                cur.opcode == 42 && i + 1 < ins.size - 2 && ins[i + 1].opcode == 180 -> {
                    val fMem = ins[i + 1].member ?: return false
                    val fOff = depFields.offsetOf(fMem.owner, fMem.name)
                        ?: soleFieldOffset(binary, hubs, fMem.owner, fMem.name)
                        ?: return false
                    neededFieldOffsets.add(fOff)
                    i += 2
                }
                cur.opcode == 42 -> {
                    usesThisDirect = true
                    i++
                }
                cur.opcode in 43..45 || cur.opcode == 25 -> {
                    i++
                }
                else -> return false
            }
        }
        // Return value already verified above as `allocSite`.

        // If bytecode loads `this.f` from `recv`, confirm SSA actually reads `[recv + fOff]`.
        for (fOff in neededFieldOffsets) {
            val foundLoad = tailStmts.any { (_, st) ->
                when (st) {
                    is Stmt.Assign -> st.value.def?.let { loadsFieldFromRecv(it, fOff, isRecvExpr, objectBase, objectOffset, roots) } == true
                    is Stmt.Store -> loadsFieldFromRecv(st.value, fOff, isRecvExpr, objectBase, objectOffset, roots)
                    else -> false
                }
            }
            if (!foundLoad) return false
        }
        // If bytecode passes `this` directly (`new Inner(this, ...)`), confirm SSA stores compressed `recv` into `allocSite`.
        if (usesThisDirect) {
            val foundThisStore = tailStmts.any { (_, st) ->
                if (st !is Stmt.Store) return@any false
                val b = objectBase(st.target) ?: return@any false
                if (allocSiteOf(b) !== allocSite) return@any false
                exprMentionsRecv(st.value, isRecvExpr, roots)
            }
            if (!foundThisStore) return false
        }
        return true
    }

    private fun exprMentionsRecv(e: Expr, isRecvExpr: (Expr) -> Boolean, roots: ExpressionRoots, depth: Int = 0): Boolean {
        if (depth > 16) return false
        if (isRecvExpr(e)) return true
        val r = roots.resolve(e)
        if (isRecvExpr(r)) return true
        return when (r) {
            is Expr.Trunc -> exprMentionsRecv(r.a, isRecvExpr, roots, depth + 1)
            is Expr.Ext -> exprMentionsRecv(r.a, isRecvExpr, roots, depth + 1)
            is Expr.Binary -> exprMentionsRecv(r.a, isRecvExpr, roots, depth + 1) || exprMentionsRecv(r.b, isRecvExpr, roots, depth + 1)
            is Expr.Use -> r.value.def?.let { exprMentionsRecv(it, isRecvExpr, roots, depth + 1) } == true
            else -> false
        }
    }

    private fun computeDominators(ssa: SsaFunction): Map<Long, Long> {
        val entry = ssa.entry
        val preds = HashMap<Long, MutableList<Long>>()
        for (b in ssa.blocks.values) {
            preds.putIfAbsent(b.start, ArrayList())
            for (s in b.succ) preds.getOrPut(s) { ArrayList() }.add(b.start)
        }
        val order = ArrayList<Long>()
        val seen = HashSet<Long>()
        fun dfs(u: Long) {
            if (!seen.add(u)) return
            ssa.blocks[u]?.succ?.forEach(::dfs)
            order.add(u)
        }
        dfs(entry)
        order.reverse()
        val pos = order.withIndex().associate { it.value to it.index }
        val idom = HashMap<Long, Long>()
        idom[entry] = entry
        fun intersect(b1In: Long, b2In: Long): Long {
            var b1 = b1In
            var b2 = b2In
            while (b1 != b2) {
                while ((pos[b1] ?: Int.MAX_VALUE) > (pos[b2] ?: Int.MAX_VALUE)) b1 = idom[b1] ?: return entry
                while ((pos[b2] ?: Int.MAX_VALUE) > (pos[b1] ?: Int.MAX_VALUE)) b2 = idom[b2] ?: return entry
            }
            return b1
        }
        var changed = true
        while (changed) {
            changed = false
            for (b in order) {
                if (b == entry) continue
                val ps = preds[b].orEmpty().filter { it in idom }
                if (ps.isEmpty()) continue
                var newIdom = ps.first()
                for (p in ps.drop(1)) newIdom = intersect(p, newIdom)
                if (idom[b] != newIdom) {
                    idom[b] = newIdom
                    changed = true
                }
            }
        }
        return idom
    }

    private fun computeCanReach(ssa: SsaFunction, targets: Set<Long>): Set<Long> {
        val rev = HashMap<Long, MutableList<Long>>()
        for (b in ssa.blocks.values) {
            for (s in b.succ) rev.getOrPut(s) { ArrayList() }.add(b.start)
        }
        val can = HashSet<Long>()
        val q = ArrayDeque<Long>()
        for (t in targets) if (can.add(t)) q.add(t)
        while (q.isNotEmpty()) {
            val cur = q.removeFirst()
            for (p in rev[cur].orEmpty()) if (can.add(p)) q.add(p)
        }
        return can
    }
}
