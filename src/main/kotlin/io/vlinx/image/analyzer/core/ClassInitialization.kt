package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.ir1.analysis.NativeSavedRegisters

/** Restore SVM's optional initialization slow path as the JVM's class initialization barrier. */
internal class ClassInitialization private constructor(private val binary: BinaryFile) {
    data class Target(val info: Long, val owner: String)
    private val hubs = Hubs.of(binary)
    private val required = HashSet<String>()
    fun required(owner: String) = owner in required

    private val abi = TargetAbi.of(binary)

    private fun heapOffset(e: Expr): Long? {
        val roots = ExpressionRoots()
        var bases = 0
        var offset = 0L
        fun term(x: Expr): Boolean = when (val r = roots.resolve(x)) {
            is Expr.Binary -> r.op == BinOp.ADD && r.width == 8 && term(r.a) && term(r.b)
            is Expr.Entry -> TargetAbi.isHeapBase(r.loc).also { if (it) bases++ }
            is Expr.Const -> (r.width == 8).also { if (it) offset += r.value }
            else -> false
        }
        return if (term(e) && bases == 1) offset else null
    }

    private fun rawTarget(site: CallSite): Target? {
        if (!NativeSavedRegisters.isClassInitialization(site.target?.let(binary.svmMapping()::getMethodName))) return null
        val info = site.env[abi.intArg(0)]?.let(::heapOffset) ?: return null
        val hub = site.env[abi.intArg(1)]?.let(::heapOffset)?.let(hubs::hubAt) ?: return null
        if (binary.heapObjectClassName(info) != INFO) return null
        return Target(info, hub.name)
    }

    fun target(site: CallSite): Target? {
        val t = rawTarget(site) ?: return null
        if (!hubs.isUser(t.owner)) return null
        required.add(t.owner)
        return t
    }

    private val fullStates = HashMap<Long, Boolean>()
    private fun fullyInitialized(offset: Long): Boolean = fullStates.getOrPut(offset) {
        if (binary.heapObjectClassName(offset) != STATE) return@getOrPut false
        val size = hubs.instanceSize(STATE) ?: return@getOrPut false
        // This runtime enum has no user fields. Its sole String reference is
        // Enum.name; validate the actual image object rather than a numeric ordinal.
        val names = (4L until size step 4).mapNotNull { field ->
            val ref = binary.readHeapReference(offset, field) ?: return@mapNotNull null
            (binary.getInstanceFromHeap(ref)?.value as? StringInstanceInfo)?.value
        }
        names.singleOrNull() == "FullyInitialized"
    }

    private val fullyInitializedInfos = HashMap<Long, Boolean>()

    /**
     * Proves from the image heap whether [info] (`ClassInitializationInfo`) already has
     * `initState == InitState.FullyInitialized`. On GraalVM 25, build-time-initialized classes
     * with `typeReached != UNTRACKED` still emit `slowPathRequired` checks that only call
     * `slowPath` to execute `markReached(hub)` with zero Java `<clinit>` side effects.
     */
    private fun isFullyInitializedInfo(info: Long): Boolean = fullyInitializedInfos.getOrPut(info) {
        if (binary.heapObjectClassName(info) != INFO) return@getOrPut false
        val size = hubs.instanceSize(INFO) ?: return@getOrPut false
        val states = (4L until size step 4).mapNotNull { field ->
            val ref = binary.readHeapReference(info, field) ?: return@mapNotNull null
            ref.takeIf { binary.heapObjectClassName(it) == STATE }
        }
        states.singleOrNull()?.let(::fullyInitialized) == true
    }

    /** True when [site] is a GraalVM 25 `ClassInitializationInfo.slowPath` call for an already-initialized class (`typeReached`-only). */
    fun isTypeReachedOnly(site: CallSite): Boolean {
        val t = rawTarget(site) ?: return false
        return isFullyInitializedInfo(t.info)
    }

    fun guards(ssa: SsaFunction): Map<Long, Long> {
        val rawTargets = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
            .mapNotNull { st -> rawTarget(st.site)?.let { st.site to it } }.toMap()
        if (rawTargets.isEmpty()) return emptyMap()
        val infos = rawTargets.values.map { it.info }.toSet()
        val targetByInfo = rawTargets.values.associateBy { it.info }
        val size = hubs.instanceSize(INFO) ?: return emptyMap()
        fun info(load: Expr.Load, constant: Expr.Const): Long? {
            val slot = heapOffset(load.address) ?: return null
            if (load.width == 4 && constant.width == 4) {
                if (!fullyInitialized((constant.value and 0xffffffffL) * 8)) return null
                val base = infos.singleOrNull { slot >= it + 4 && slot + 4 <= it + size } ?: return null
                val state = (binary.readIntFromHeap(slot).toLong() and 0xffffffffL) * 8
                return base.takeIf { binary.heapObjectClassName(state) == STATE }
            }
            if (load.width == 1 && constant.width == 1 && constant.value == 0L) {
                // GraalVM 25: `cmp byte ptr [info + slowPathRequired], 0; jne slowPath`
                val base = infos.singleOrNull { slot >= it + 4 && slot + 1 <= it + size } ?: return null
                val raw = runCatching { binary.readHeapBytes(slot, 1)[0].toInt() and 0xff }.getOrNull() ?: return null
                return base.takeIf { raw == 0 || raw == 1 }
            }
            return null
        }
        val steps = ssa.blocks.mapValues { (_, block) ->
            val calls = block.stmts.filterIsInstance<Stmt.Call>()
            val handlers = calls.flatMap { it.site.handlers }.toSet()
            ClassInitializationGuards.Step((block.succ - handlers).singleOrNull(),
                calls.mapNotNull { rawTargets[it.site]?.info },
                block.stmts.all { it is Stmt.Assign || it is Stmt.Call && it.site in rawTargets })
        }
        return buildMap {
            for (block in ssa.blocks.values) {
                val branch = block.stmts.lastOrNull() as? Stmt.Branch ?: continue
                val guard = ClassInitializationGuards.guard(branch, ::info) ?: continue
                if (!ClassInitializationGuards.optionalCallPath(guard.slow, guard.fast, guard.info, steps)) continue
                if (isFullyInitializedInfo(guard.info)) {
                    // Build-time initialized (`typeReached`-only slowPath): no JVM `<clinit>` semantics.
                    put(block.start, guard.fast)
                } else {
                    val t = targetByInfo[guard.info] ?: continue
                    if (hubs.isUser(t.owner)) {
                        required.add(t.owner)
                        put(block.start, guard.slow)
                    }
                }
            }
        }
    }

    companion object {
        private const val INFO = "com.oracle.svm.core.classinitialization.ClassInitializationInfo"
        private const val STATE = "com.oracle.svm.core.classinitialization.ClassInitializationInfo\$InitState"
        private val cache = java.util.WeakHashMap<BinaryFile, ClassInitialization>()
        fun of(binary: BinaryFile): ClassInitialization = synchronized(cache) { cache.getOrPut(binary) { ClassInitialization(binary) } }
    }
}

internal object ClassInitializationGuards {
    data class Guard(val info: Long, val slow: Long, val fast: Long)
    data class Step(val next: Long?, val calls: List<Long>, val transparent: Boolean)

    private fun peelWord(roots: ExpressionRoots, e: Expr): Expr {
        var cur = roots.resolve(e)
        var hops = 0
        while (hops++ < 8) {
            cur = when (val c = cur) {
                is Expr.Trunc -> if (c.width == 4) roots.resolve(c.a) else return cur
                is Expr.Ext -> if (!c.signed && c.a.width == 4) roots.resolve(c.a) else return cur
                else -> return cur
            }
        }
        return cur
    }

    private fun peelByte(roots: ExpressionRoots, e: Expr): Expr {
        var cur = roots.resolve(e)
        var hops = 0
        while (hops++ < 8) {
            cur = when (val c = cur) {
                is Expr.Trunc -> if (c.width == 1) roots.resolve(c.a) else return cur
                is Expr.Ext -> if (c.a.width == 1) roots.resolve(c.a) else return cur
                else -> return cur
            }
        }
        return cur
    }

    fun guard(branch: Stmt.Branch, info: (Expr.Load, Expr.Const) -> Long?): Guard? {
        val roots = ExpressionRoots()
        val cond = roots.resolve(branch.cond) as? Expr.Cond ?: return null
        if (cond.cc !in setOf(Cc.E, Cc.NE)) return null
        val flags = roots.resolve(cond.flags) as? Expr.Flags ?: return null
        val target = when {
            flags.kind == FlagKind.CMP && flags.operandWidth == 4 -> {
                val a = peelWord(roots, flags.a); val b = peelWord(roots, flags.b)
                when {
                    a is Expr.Load && b is Expr.Const -> info(a, b)
                    b is Expr.Load && a is Expr.Const -> info(b, a)
                    else -> null
                }
            }
            flags.kind == FlagKind.CMP && flags.operandWidth == 1 -> {
                val a = peelByte(roots, flags.a); val b = peelByte(roots, flags.b)
                when {
                    a is Expr.Load && b is Expr.Const -> info(a, b)
                    b is Expr.Load && a is Expr.Const -> info(b, a)
                    else -> null
                }
            }
            flags.kind == FlagKind.TEST && flags.a == flags.b -> {
                val a = peelByte(roots, flags.a)
                if (a is Expr.Load && a.width == 1) info(a, Expr.Const(0, 1)) else null
            }
            else -> null
        } ?: return null
        return if (cond.cc == Cc.NE) Guard(target, branch.taken, branch.fallthrough)
            else Guard(target, branch.fallthrough, branch.taken)
    }

    /** Both arms must rejoin, with only register copies and one matching barrier on the slow arm. */
    fun optionalCallPath(slow: Long, fast: Long, info: Long, steps: Map<Long, Step>): Boolean {
        val fastPath = HashSet<Long>()
        var at: Long? = fast
        while (at != null && fastPath.add(at)) {
            val step = steps[at] ?: break
            if (!step.transparent || step.calls.isNotEmpty()) break
            at = step.next
        }
        val seen = HashSet<Long>()
        var count = 0
        at = slow
        while (at != null && seen.add(at)) {
            if (at in fastPath) return count == 1
            val step = steps[at] ?: return false
            if (!step.transparent || step.calls.any { it != info }) return false
            count += step.calls.size
            if (count > 1) return false
            at = step.next
        }
        return false
    }
}
