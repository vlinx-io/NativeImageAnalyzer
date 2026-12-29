package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.logging.Logger
import java.util.WeakHashMap

/**
 * Recovers constructors whose standalone `<init>` was completely inlined at allocation sites,
 * using GraalVM `DynamicHub$ReflectionMetadata` constructor encodings paired with binary
 * allocation field-initialization proofs. Never synthesizes constructors when a 0-arg
 * reflected constructor exists or when binary allocation stores disagree.
 */
internal class ReflectedConstructorBodies private constructor(
    private val binary: BinaryFile,
    private val recovered: Map<String, List<RecoveredConstructor>>
) {
    data class RecoveredParam(
        val index: Int,
        val name: String,
        val type: String,
        val annotations: List<String>,
        val fieldOffset: Long,
        val fieldWidth: Int
    )

    data class RecoveredConstructor(
        val owner: String,
        val isPublic: Boolean,
        val annotations: List<String>,
        val exceptions: List<String>,
        val params: List<RecoveredParam>,
        val instanceSize: Int
    )

    data class AllocationMatch(
        val constructor: RecoveredConstructor,
        val args: List<Expr>,
        val argTypes: List<String>,
        val consumedStores: Set<Stmt.Store>
    )

    fun constructorsFor(className: String): List<RecoveredConstructor> =
        recovered[className].orEmpty()

    /** Registers recovered field & constructor declarations into [facts] so they emit cleanly even if allocator classes aren't analyzed. */
    fun registerInto(className: String, facts: ProgramFacts) {
        val list = recovered[className] ?: return
        val enums = Enums.of(binary)
        for ((idx, ctor) in list.withIndex()) {
            for (p in ctor.params) {
                facts.recordFieldStore(className, p.fieldOffset, p.fieldWidth, p.type)
            }
            val access = if (ctor.isPublic) "public " else ""
            val paramTypes = ctor.params.map { it.type }
            facts.recordConstructorAccess(className, paramTypes, access)
            val simpleName = className.substringAfterLast('.')
            val paramsText = ctor.params.joinToString(", ") { p ->
                val anns = if (p.annotations.isEmpty()) "" else p.annotations.joinToString(" ") + " "
                "$anns${p.type} ${p.name}"
            }
            val throwsClause = if (ctor.exceptions.isEmpty()) "" else " throws ${ctor.exceptions.joinToString(", ")}"
            val assignments = ctor.params.joinToString("\n") { p ->
                val fieldName = enums.fieldName(className, p.fieldOffset)
                "    this.$fieldName = ${p.name};"
            }
            val annPrefix = if (ctor.annotations.isEmpty()) "" else ctor.annotations.joinToString("\n") + "\n"
            val body = "$annPrefix$simpleName($paramsText)$throwsClause {\n$assignments\n}"
            val syntheticTarget = -0x520000L - (className.hashCode().toLong() and 0xFFFFFL) * 16L - idx
            facts.recordConstructor(className, syntheticTarget, body, fromFullPipeline = true, parameters = paramTypes)
        }
    }

    /**
     * Matches an inlined allocation of [owner] in [ssa] against a recovered reflected constructor,
     * returning constructor arguments and the field stores that collapse into `new Owner(args...)`.
     */
    fun matchAllocation(
        owner: String,
        ssa: SsaFunction,
        allocSite: CallSite,
        roots: ExpressionRoots
    ): AllocationMatch? {
        val candidates = recovered[owner] ?: return null
        val allocVals = collectAllocValues(ssa, allocSite)
        val allocStores = ArrayList<Pair<Stmt.Store, Long>>()
        for (b in ssa.blocks.values) {
            for (st in b.stmts) {
                if (st is Stmt.Store) {
                    val (tb, to) = sumAddConstRaw(st.target, roots)
                    if (to in 4L until (candidates.first().instanceSize.toLong()) && isSameAlloc(tb, allocSite, allocVals)) {
                        allocStores.add(st to to)
                    }
                }
            }
        }
        if (allocStores.isEmpty()) return null
        val storeByOff = allocStores.associate { (s, o) -> o to s }
        val hubs = Hubs.of(binary)
        val matched = ArrayList<AllocationMatch>()
        for (ctor in candidates) {
            val expectedOffs = ctor.params.map { it.fieldOffset }.toSet()
            if (!expectedOffs.all { it in storeByOff }) continue
            // Any other stores inside the newly allocated object must be constant zeros (padding / default zero init).
            val extras = allocStores.filter { it.second !in expectedOffs }
            if (extras.any { (st, _) -> (roots.resolve(st.value) as? Expr.Const)?.value != 0L }) continue

            val args = ArrayList<Expr>(ctor.params.size)
            val argTypes = ArrayList<String>(ctor.params.size)
            val consumed = LinkedHashSet<Stmt.Store>()
            var ok = true
            for (p in ctor.params) {
                val st = storeByOff.getValue(p.fieldOffset)
                if (st.width != p.fieldWidth) { ok = false; break }
                val value = extractParamValue(st.value, p.type, p.fieldWidth, hubs, roots)
                if (value == null) { ok = false; break }
                args.add(value)
                argTypes.add(p.type)
                consumed.add(st)
            }
            if (ok) {
                extras.forEach { consumed.add(it.first) }
                matched.add(AllocationMatch(ctor, args, argTypes, consumed))
            }
        }
        return matched.singleOrNull()
    }

    companion object {
        private val cache = WeakHashMap<BinaryFile, ReflectedConstructorBodies>()

        fun of(binary: BinaryFile): ReflectedConstructorBodies = synchronized(cache) {
            cache.getOrPut(binary) { discover(binary) }
        }

        private fun discover(binary: BinaryFile): ReflectedConstructorBodies {
            val mapping = binary.svmMapping()
            val hubs = Hubs.of(binary)
            val encoded = EncodedReflectionConstructors.of(binary)
            val sorted = mapping.getMappedMethods().entries.sortedBy { it.key }
            val mappedCtorsByClass = HashMap<String, Int>()
            val methodsByPkgPrefix = HashMap<String, MutableList<Pair<SVMMethodMapping.MethodInfo, Long>>>()
            val allWithNext = ArrayList<Pair<SVMMethodMapping.MethodInfo, Long>>(sorted.size)
            for (idx in sorted.indices) {
                val (addr, info) = sorted[idx]
                if (info.methodName == "<init>") {
                    mappedCtorsByClass[info.className] = (mappedCtorsByClass[info.className] ?: 0) + 1
                }
                val next = sorted.getOrNull(idx + 1)?.key ?: (addr + 4096L)
                val entry = info to next
                allWithNext.add(entry)
                var dot = info.className.indexOf('.')
                while (dot > 0) {
                    val prefix = info.className.substring(0, dot)
                    methodsByPkgPrefix.getOrPut(prefix) { ArrayList() }.add(entry)
                    dot = info.className.indexOf('.', dot + 1)
                }
            }
            val recoveredMap = LinkedHashMap<String, List<RecoveredConstructor>>()

            // Check every user class that has complete reflected constructors and lacks a standalone <init>.
            for (hub in hubs.allHubs()) {
                val className = hub.name
                if (!Signatures.isUserClass(binary, className) && !RuntimeDependencies.contains(binary, className)) continue
                val reflectCtors = encoded.forClass(className) ?: continue
                if (reflectCtors.isEmpty()) continue
                // Never guess when a 0-arg constructor is declared or when standalone constructors exist for this param count.
                if (reflectCtors.any { it.parameters.isEmpty() }) continue
                val mappedCount = mappedCtorsByClass[className] ?: 0
                if (mappedCount > 0) continue
                val instanceSize = hubs.instanceSize(className) ?: continue
                if (instanceSize < 8) continue

                val nonEmptyCtors = reflectCtors.filter { it.parameters.isNotEmpty() }
                if (nonEmptyCtors.isEmpty()) continue

                val pkg = className.substringBeforeLast('.', "")
                val candidates = if (pkg.isNotEmpty()) methodsByPkgPrefix[pkg].orEmpty() else allWithNext
                val allocSites = findAllocatorMethods(binary, candidates, hub.offset)
                if (allocSites.isEmpty()) continue

                val recoveredList = ArrayList<RecoveredConstructor>()
                for (rc in nonEmptyCtors) {
                    val rec = proveConstructorFromAllocators(binary, mapping, hubs, className, instanceSize, hub.offset, rc, allocSites)
                        ?: continue
                    recoveredList.add(rec)
                }
                if (recoveredList.size == nonEmptyCtors.size && recoveredList.isNotEmpty()) {
                    recoveredMap[className] = recoveredList
                }
            }
            return ReflectedConstructorBodies(binary, recoveredMap)
        }

        /** Finds user methods whose native code references `className`'s DynamicHub offset (fast 4-byte LE scan on code bytes). */
        private fun findAllocatorMethods(
            binary: BinaryFile,
            candidates: List<Pair<SVMMethodMapping.MethodInfo, Long>>,
            hubOffset: Long
        ): List<SVMMethodMapping.MethodInfo> {
            val targetTag = hubOffset.toInt()
            val b0 = (targetTag and 0xFF).toByte()
            val b1 = ((targetTag ushr 8) and 0xFF).toByte()
            val b2 = ((targetTag ushr 16) and 0xFF).toByte()
            val b3 = ((targetTag ushr 24) and 0xFF).toByte()
            val shiftedTag = (hubOffset shl 2).toInt()
            val s0 = (shiftedTag and 0xFF).toByte()
            val s1 = ((shiftedTag ushr 8) and 0xFF).toByte()
            val s2 = ((shiftedTag ushr 16) and 0xFF).toByte()
            val s3 = ((shiftedTag ushr 24) and 0xFF).toByte()

            val hits = ArrayList<SVMMethodMapping.MethodInfo>()
            for ((info, next) in candidates) {
                val addr = info.address
                val size = (next - addr).coerceIn(1L, 32768L).toInt()
                val bytes = try { binary.readMemory(addr, size) } catch (_: Throwable) { continue }
                var found = false
                for (k in 0..(bytes.size - 4)) {
                    if ((bytes[k] == b0 && bytes[k + 1] == b1 && bytes[k + 2] == b2 && bytes[k + 3] == b3) ||
                        (bytes[k] == s0 && bytes[k + 1] == s1 && bytes[k + 2] == s2 && bytes[k + 3] == s3)) {
                        found = true; break
                    }
                }
                if (found) hits.add(info)
            }
            return hits
        }

        private fun proveConstructorFromAllocators(
            binary: BinaryFile,
            mapping: SVMMethodMapping,
            hubs: Hubs,
            className: String,
            instanceSize: Int,
            hubOffset: Long,
            rc: EncodedReflectionConstructors.Constructor,
            allocSites: List<SVMMethodMapping.MethodInfo>
        ): RecoveredConstructor? {
            if (rc.parameters.isEmpty()) return null
            val expectedWidths = rc.parameters.map { RuntimeDependencyFields.storageWidth(javaToDescriptor(it.type)) ?: return null }
            val expectedTag = hubOffset shl 2
            val roots = ExpressionRoots()
            val observedMappings = LinkedHashSet<List<Long>>()

            for (mi in allocSites) {
                // Reject if the allocator contains inlined calls inside `className.<init>` (the constructor
                // transforms its arguments or has side effects, e.g. `Counter.builder(...).register(registry)`).
                val nextAddr = mapping.getNextMethodAddr(mi.address).let { if (it > mi.address) it else mi.address + 4096L }
                val hasInlinedCtorWork = mapping.getInlineStacksForRange(mi.address, nextAddr).values.any { stk ->
                    val cIdx = stk.indexOfFirst { it.className == className && it.methodName == "<init>" }
                    cIdx > 0 && stk.take(cIdx).any { inner ->
                        !(inner.className == "java.lang.Object" && inner.methodName == "<init>") &&
                            !inner.className.startsWith("com.oracle.svm.")
                    }
                }
                if (hasInlinedCtorWork) return null

                val abi = TargetAbi.of(binary)
                val flow = NativeStaticInitialization.graph(binary, mi.address, true) ?: continue
                val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { continue }
                // Apply pre-strip interface getter rewrite so e.g. `AutowiredArguments.get(0..k-1)` is recognized cleanly.
                val awCalls = InlinedDependencyOps.rewriteAutowiredArguments(binary, ssa, flow, mapping)
                val getIndexBySite = HashMap<CallSite, Int>()
                for ((cs, sig) in awCalls) {
                    if (sig.owner == "org.springframework.beans.factory.aot.AutowiredArguments" && sig.name == "get") {
                        val idx = (cs.env[ssa.abi.intArg(1)] as? Expr.Const)?.value?.toInt()
                        if (idx != null && idx >= 0) getIndexBySite[cs] = idx
                    }
                }

                val allocSets = findHubAllocValueSets(ssa, expectedTag, hubOffset, mapping, roots, abi)
                for (allocVals in allocSets) {
                    val stores = ArrayList<Pair<Stmt.Store, Long>>()
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st is Stmt.Store) {
                                val (tb, to) = sumAddConstRaw(st.target, roots)
                                if (to in 4L until instanceSize.toLong() && isInAllocSet(tb, allocVals)) {
                                    stores.add(st to to)
                                }
                            }
                        }
                    }
                    if (stores.isEmpty()) continue
                    val nonZero = stores.filter { (st, _) -> (roots.resolve(st.value) as? Expr.Const)?.value != 0L }
                    if (rc.parameters.size == 1) {
                        val candidate = nonZero.singleOrNull() ?: stores.singleOrNull { it.second == 4L } ?: return null
                        if (candidate.first.width != expectedWidths[0]) return null
                        // Verify the stored value comes directly from param 0 (not transformed by another call).
                        val extracted = extractParamValue(candidate.first.value, rc.parameters[0].type, candidate.first.width, hubs, roots) ?: return null
                        val callSite = (roots.resolve(extracted) as? Expr.CallResult)?.call
                            ?: ResultUses.calls(listOf(extracted to extracted.width)).singleOrNull()
                        if (callSite != null && callSite !in getIndexBySite) return null
                        if (getIndexBySite.isNotEmpty() && callSite != null && getIndexBySite[callSite] != 0) return null
                        observedMappings.add(listOf(candidate.second))
                    } else {
                        if (nonZero.size != rc.parameters.size || getIndexBySite.isEmpty()) return null
                        val byParam = HashMap<Int, Long>()
                        for ((st, off) in nonZero) {
                            val extracted = extractParamValue(st.value, "java.lang.Object", st.width, hubs, roots) ?: return null
                            val site = (roots.resolve(extracted) as? Expr.CallResult)?.call
                                ?: ResultUses.calls(listOf(extracted to extracted.width)).singleOrNull { it in getIndexBySite }
                                ?: return null
                            val idx = getIndexBySite[site] ?: return null
                            if (idx !in rc.parameters.indices || st.width != expectedWidths[idx]) return null
                            if (byParam.put(idx, off) != null) return null
                        }
                        if (byParam.size != rc.parameters.size) return null
                        val ordered = rc.parameters.indices.map { byParam.getValue(it) }
                        if (ordered.toSet().size != rc.parameters.size) return null
                        observedMappings.add(ordered)
                    }
                }
            }
            val paramOffsets = observedMappings.singleOrNull() ?: return null
            val recoveredParams = rc.parameters.mapIndexed { i, p ->
                RecoveredParam(i, p.name ?: "arg$i", p.type, p.annotations, paramOffsets[i], expectedWidths[i])
            }
            Logger.INFO("ReflectedConstructorBodies recovered $className(${recoveredParams.joinToString { "${it.type} ${it.name}@+${it.fieldOffset}" }})")
            return RecoveredConstructor(
                owner = className,
                isPublic = rc.isPublic,
                annotations = rc.annotations,
                exceptions = rc.exceptions,
                params = recoveredParams,
                instanceSize = instanceSize
            )
        }

        private fun findHubAllocValueSets(
            ssa: SsaFunction,
            expectedTag: Long,
            hubOffset: Long,
            mapping: SVMMethodMapping,
            roots: ExpressionRoots,
            abi: TargetAbi = TargetAbi.LINUX_AMD64
        ): List<Pair<Set<SsaValue>, Set<CallSite>>> {
            val tlabRoots = LinkedHashSet<SsaValue>()
            val slowSites = LinkedHashSet<CallSite>()
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Call) {
                        val name = st.site.target?.let { mapping.getMethodName(it) }.orEmpty()
                        if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewInstance(name) && st.site.env[ssa.abi.intArg(0)]?.let {
                                val (rb, ro) = sumAddConst(it, roots)
                                (TargetAbi.isHeapBaseEntry(rb) && ro == hubOffset) ||
                                    hubTagConst(it, roots) == expectedTag
                            } == true) {
                            slowSites.add(st.site)
                        }
                    }
                    if (st is Stmt.Store && st.width == 4) {
                        val (tb, to) = sumAddConstRaw(st.target, roots)
                        val sv = directDefiningSsaVal(tb)
                        if (to == 0L && sv != null && hubTagConst(st.value, roots) == expectedTag) {
                            tlabRoots.add(sv)
                        }
                    }
                }
            }
            if (tlabRoots.isEmpty() && slowSites.isEmpty()) return emptyList()
            val vals = LinkedHashSet<SsaValue>(tlabRoots)
            var changed = true
            while (changed) {
                changed = false
                for (b in ssa.blocks.values) {
                    for (p in b.phis) {
                        val ins = p.phiInputs?.values ?: continue
                        if (ins.isNotEmpty() && ins.any { inp ->
                                (inp is Expr.Use && inp.value in vals) || (inp as? Expr.CallResult)?.call in slowSites
                            } && vals.add(p)) {
                            changed = true
                        }
                    }
                    for (st in b.stmts) {
                        if (st !is Stmt.Assign) continue
                        val d = st.value.def ?: continue
                        if (((d is Expr.Use && d.value in vals) || (d as? Expr.CallResult)?.call in slowSites) && vals.add(st.value)) {
                            changed = true
                        }
                    }
                }
            }
            return listOf(vals to slowSites)
        }

        private fun isInAllocSet(e: Expr, pair: Pair<Set<SsaValue>, Set<CallSite>>): Boolean {
            if (e is Expr.Use && e.value in pair.first) return true
            if (e is Expr.CallResult && e.call in pair.second) return true
            return false
        }

        private fun collectAllocValues(ssa: SsaFunction, allocSite: CallSite): Set<SsaValue> {
            val vals = LinkedHashSet<SsaValue>()
            var changed = true
            while (changed) {
                changed = false
                for (b in ssa.blocks.values) {
                    for (p in b.phis) {
                        val ins = p.phiInputs?.values ?: continue
                        if (ins.isNotEmpty() && ins.any { (it is Expr.CallResult && it.call === allocSite) || (it is Expr.Use && it.value in vals) } && vals.add(p)) {
                            changed = true
                        }
                    }
                    for (st in b.stmts) {
                        if (st !is Stmt.Assign) continue
                        val d = st.value.def ?: continue
                        if (((d is Expr.CallResult && d.call === allocSite) || (d is Expr.Use && d.value in vals)) && vals.add(st.value)) {
                            changed = true
                        }
                    }
                }
            }
            return vals
        }

        private fun isSameAlloc(e: Expr, allocSite: CallSite, vals: Set<SsaValue>): Boolean =
            (e is Expr.CallResult && e.call === allocSite) || (e is Expr.Use && e.value in vals)

        private fun directDefiningSsaVal(e: Expr): SsaValue? {
            var cur = e
            for (step in 0 until 8) {
                val c = cur as? Expr.Use ?: return null
                val v = c.value
                val d = v.def
                if (d is Expr.Use) cur = d else return v
            }
            return null
        }

        private fun extractParamValue(
            e: Expr,
            paramType: String,
            width: Int,
            hubs: Hubs,
            roots: ExpressionRoots
        ): Expr? {
            val r = roots.resolve(e)
            if (paramType !in setOf("boolean", "byte", "short", "char", "int", "long", "float", "double") && width == 4) {
                // Decompress reference pointer
                val t = if (r is Expr.Trunc && r.width == 4) roots.resolve(r.a) else r
                if (t is Expr.Binary && t.op == BinOp.SHR && (roots.resolve(t.b) as? Expr.Const)?.value == 3L) {
                    val sub = roots.resolve(t.a) as? Expr.Binary
                    if (sub != null && sub.op == BinOp.SUB && TargetAbi.isHeapBaseEntry(roots.resolve(sub.b))) {
                        return resolvePreservingCallResult(sub.a, roots)
                    }
                }
            }
            return if (r is Expr.Trunc && r.width == width) resolvePreservingCallResult(r.a, roots)
            else resolvePreservingCallResult(e, roots)
        }

        private fun resolvePreservingCallResult(x: Expr, roots: ExpressionRoots): Expr {
            val r = roots.resolve(x)
            if (r !is Expr.CallResult) return r
            var cur = x
            repeat(64) {
                when (val node = cur) {
                    is Expr.Use -> {
                        val def = node.value.def ?: return node
                        if (def is Expr.CallResult) return node
                        cur = def
                    }
                    is Expr.Ext -> {
                        if (!node.signed && node.width == 8 && node.a.width == 4) {
                            val low = resolvePreservingCallResult(node.a, roots)
                            if (low is Expr.Trunc && low.width == 4) cur = low.a else return node
                        } else {
                            return node
                        }
                    }
                    else -> return node
                }
            }
            return cur
        }

        private fun hubTagConst(e: Expr, roots: ExpressionRoots): Long? {
            var cur = roots.resolve(e)
            if (cur is Expr.Trunc && cur.width == 4) cur = roots.resolve(cur.a)
            if (cur is Expr.Const) return cur.value
            if (cur is Expr.Binary && cur.op == BinOp.SHL && (roots.resolve(cur.b) as? Expr.Const)?.value == 2L) {
                val sub = roots.resolve(cur.a) as? Expr.Binary ?: return null
                if (sub.op == BinOp.SUB && TargetAbi.isHeapBaseEntry(roots.resolve(sub.b))) {
                    val (b2, off2) = sumAddConst(sub.a, roots)
                    if (TargetAbi.isHeapBaseEntry(b2)) return off2 shl 2
                }
            }
            return null
        }

        private fun sumAddConst(e: Expr, roots: ExpressionRoots): Pair<Expr, Long> {
            val nonConst = ArrayList<Expr>()
            var off = 0L
            fun walk(x: Expr) {
                val rx = roots.resolve(x)
                if (rx is Expr.Binary && rx.op == BinOp.ADD && rx.width == 8) {
                    walk(rx.a); walk(rx.b)
                } else if (rx is Expr.Const) {
                    off += rx.value
                } else {
                    nonConst.add(rx)
                }
            }
            walk(e)
            if (nonConst.isEmpty()) return Expr.Const(0, 8) to off
            var combined = nonConst[0]
            for (i in 1 until nonConst.size) combined = Expr.Binary(BinOp.ADD, combined, nonConst[i], 8)
            return combined to off
        }

        private fun sumAddConstRaw(e: Expr, roots: ExpressionRoots): Pair<Expr, Long> {
            val nonConst = ArrayList<Expr>()
            var off = 0L
            fun walk(x: Expr) {
                val rx = roots.resolve(x)
                if (rx is Expr.Binary && rx.op == BinOp.ADD && rx.width == 8) {
                    walk(rx.a); walk(rx.b)
                } else if (rx is Expr.Const) {
                    off += rx.value
                } else {
                    nonConst.add(x)
                }
            }
            walk(e)
            if (nonConst.isEmpty()) return Expr.Const(0, 8) to off
            var combined = nonConst[0]
            for (i in 1 until nonConst.size) combined = Expr.Binary(BinOp.ADD, combined, nonConst[i], 8)
            return combined to off
        }

        private fun javaToDescriptor(type: String): String = when {
            type.endsWith("[]") -> "[" + javaToDescriptor(type.removeSuffix("[]"))
            type == "boolean" -> "Z"; type == "byte" -> "B"; type == "char" -> "C"; type == "short" -> "S"
            type == "int" -> "I"; type == "long" -> "J"; type == "float" -> "F"; type == "double" -> "D"
            type == "void" -> "V"
            else -> "L${type.replace('.', '/')};"
        }
    }
}
