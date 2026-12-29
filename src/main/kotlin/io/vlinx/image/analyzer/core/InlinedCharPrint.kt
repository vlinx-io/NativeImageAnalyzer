package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame

/** Proof inputs for collapsing one deeply inlined PrintStream.print(char).
 * Inline BCIs identify the invocation, not arbitrary scheduled memory effects.
 * Those are checked separately against the String payload and the receiver lock. */
internal class InlinedCharPrint(private val f: SsaFunction, private val binary: BinaryFile,
    private val stackOf: (CallSite) -> List<ResolvedInlineFrame>?, private val allocatedType: (CallSite) -> String?) {
    data class Plan(val calls: List<Pair<Long, Stmt.Call>>, val args: List<Expr>, val stores: Set<Stmt.Store>,
        val terminal: CallSite? = null)
    private fun root(e: Expr) = CharPrintProof.root(e)
    private fun constant(e: Expr) = CharPrintProof.constant(e)
    private fun name(s: CallSite) = s.target?.let { binary.svmMapping().getMethodName(it) }?.substringBefore('(')
    private val abi = f.abi
    private fun image(e: Expr): Long? {
        val (base, off) = CharPrintProof.address(e)
        return off.takeIf { TargetAbi.isHeapBaseEntry(base) && off > 0 }
    }
    private fun key(s: CallSite): List<Pair<String, Int>>? {
        val stack = stackOf(s) ?: return null
        val api = stack.getOrNull(stack.size - 2) ?: return null
        if (api.qualifiedName != "java.io.PrintStream.print" || stack.last().bci < 0) return null
        val shapes = Signatures.shapes(binary, api.className, api.methodName).filter { api.sourceLineNumber in it.lines }
        if (shapes.singleOrNull()?.descriptor != "(C)V") return null
        return stack.takeLast(2).map { it.qualifiedName to it.bci }
    }
    private fun isSink(s: CallSite) = name(s) in setOf("java.io.PrintStream.implWrite", "java.io.PrintStream.write")
    fun hasCandidate(): Boolean = f.blocks.values.any { b -> b.stmts.any { st ->
        st is Stmt.Call && isSink(st.site) && key(st.site) != null
    } }
    /** Duplicated continuations can obscure a later character's guard. These
     * calls are only anchors for comparing their successors; none is removed. */
    fun duplicatedWrites(): List<Set<CallSite>> = f.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Call>() }
        .filter { name(it.site) == "java.io.PrintStream.write" }
        .mapNotNull { st ->
            val k = key(st.site) ?: return@mapNotNull null
            val sig = st.site.target?.let { Signatures.at(binary, it) } ?: return@mapNotNull null
            if (sig.isStatic || sig.params != listOf("java.lang.String") || sig.returnType != "void") null else k to st.site
        }.groupBy({ it.first }, { it.second }).values.filter { it.size > 1 }.map { it.toSet() }
    fun plans(): List<Plan> {
        val calls = f.blocks.values.flatMap { b -> b.stmts.filterIsInstance<Stmt.Call>().map { b.start to it } }
        return calls.filter { isSink(it.second.site) }.mapNotNull { sink ->
            val k = key(sink.second.site) ?: return@mapNotNull null
            val group = calls.filter { key(it.second.site) == k }
            if (group.count { isSink(it.second.site) } != 1) return@mapNotNull null
            prove(sink, group)
        }
    }
    private fun prove(sink: Pair<Long, Stmt.Call>, group: List<Pair<Long, Stmt.Call>>): Plan? {
        val sig = sink.second.site.target?.let { Signatures.at(binary, it) } ?: return null
        if (sig.isStatic || sig.params != listOf("java.lang.String") || sig.returnType != "void") return null
        val args = sig.locations(abi.defaultStackParamBase, abi).map { sink.second.site.env[it.first] ?: return null }
        val receiver = image(args[0]) ?: return null
        if (binary.heapObjectClassName(receiver) != "java.io.PrintStream") return null
        val string = root(args[1]) as? Expr.CallResult ?: return null
        if (!TargetAbi.isIntReturn(string.loc) || allocatedType(string.call) != "java.lang.String") return null
        val writes = f.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Store>() }
        val onString = writes.filter { CharPrintProof.address(it.target).first == string }
        // Same native String layout contract used by CorePipeline.stringAllocations.
        val payload = onString.singleOrNull { CharPrintProof.address(it.target).second == 4L && it.width == 4 } ?: return null
        val coder = onString.singleOrNull { CharPrintProof.address(it.target).second == 12L && it.width == 1 } ?: return null
        if (onString.any { it !== payload && it !== coder &&
                !(constant(it.value) == 0L && (CharPrintProof.address(it.target).second to it.width in setOf(8L to 4, 13L to 1))) }) return null
        var ptr = root(payload.value)
        if (ptr is Expr.Trunc && ptr.width == 4) ptr = root(ptr.a) else return null
        val shift = ptr as? Expr.Binary ?: return null
        if (shift.op != BinOp.SHR || constant(shift.b) != 3L) return null
        val sub = root(shift.a) as? Expr.Binary ?: return null
        if (sub.op != BinOp.SUB || !TargetAbi.isHeapBaseEntry(root(sub.b))) return null
        val character = CharPrintProof.character(f, sub.a, coder.value, allocatedType) ?: return null
        val allocations = character.buffers + string.call
        val selected = (group + f.blocks.values.flatMap { b -> b.stmts.filterIsInstance<Stmt.Call>()
            .filter { it.site in allocations }.map { b.start to it } }).distinctBy { it.second.site }
        // With write(String) still external, its call owns synchronization and
        // I/O exception handling. Only the proved character-to-String wrapper
        // is removed; user effects after this terminal call remain outside.
        if (name(sink.second.site) == "java.io.PrintStream.write") {
            if (group.any { it.second.site !== sink.second.site && it.second.site !in allocations }) return null
            return Plan(selected, listOf(args[0], Expr.Trunc(character.value, 2)),
                onString.toSet() + character.stores, sink.second.site)
        }
        val lockCalls = group.filter { name(it.second.site) in setOf(
            "java.util.concurrent.locks.AbstractQueuedSynchronizer.acquire", "java.util.concurrent.locks.AbstractQueuedSynchronizer.release") }
        if (lockCalls.map { name(it.second.site)?.substringAfterLast('.') }.toSet() != setOf("acquire", "release")) return null
        val locks = lockCalls.map { (_, call) ->
            if (call.site.env[abi.intArg(1)]?.let(::constant) != 1L) return null
            image(call.site.env[abi.intArg(0)] ?: return null) ?: return null
        }.distinct()
        val lock = locks.singleOrNull() ?: return null
        val hubs = Hubs.of(binary)
        // Follow only this instance's bounded fields, never adjacent heap objects.
        fun child(parent: Long, klass: String): Long? {
            val size = binary.heapObjectClassName(parent)?.let(hubs::instanceSize)?.takeIf { it in 8..128 } ?: return null
            return (4L until size step 4).mapNotNull { binary.readHeapReference(parent, it) }
                .filter { binary.heapObjectClassName(it) == klass }.distinct().singleOrNull()
        }
        val internal = child(receiver, "jdk.internal.misc.InternalLock") ?: return null
        val reentrant = child(internal, "java.util.concurrent.locks.ReentrantLock") ?: return null
        if (child(reentrant, "java.util.concurrent.locks.ReentrantLock\$NonfairSync") != lock) return null
        val lockSize = hubs.instanceSize("java.util.concurrent.locks.ReentrantLock\$NonfairSync") ?: return null
        val lockStores = writes.filter { st -> image(st.target)?.let { it >= lock && it < lock + lockSize } == true }
        if (lockStores.any { it.width != 4 || image(it.target)!! <= lock || image(it.target)!! + 4 > lock + lockSize }) return null
        val cas = lockStores.singleOrNull { root(it.value) is Expr.Select } ?: return null
        val select = root(cas.value) as Expr.Select
        val cond = root(select.cond) as? Expr.Cond ?: return null
        val flags = root(cond.flags) as? Expr.Flags ?: return null
        val state = root(cas.target)
        if (cond.cc != Cc.E || flags.kind != FlagKind.CMP || flags.operandWidth != 4 || constant(flags.a) != 0L ||
            root(flags.b) != Expr.Load(state, 4) || constant(select.yes) != 1L || root(select.no) != Expr.Load(state, 4)) return null
        val stateStores = lockStores.filter { root(it.target) == state }
        if (stateStores.size != 2) return null
        val decrement = CharPrintProof.low(stateStores.single { it !== cas }.value, 4) as? Expr.Binary ?: return null
        if (decrement.op != BinOp.SUB || constant(decrement.b) != 1L ||
            CharPrintProof.low(decrement.a, 4) != Expr.Load(state, 4)) return null
        val ownerStores = lockStores - stateStores.toSet()
        if (ownerStores.size != 2 || ownerStores.map { root(it.target) }.distinct().size != 1) return null
        val owner = ownerStores.singleOrNull { constant(it.value) != 0L } ?: return null
        val thread = CharPrintProof.low(owner.value, 4) as? Expr.Load ?: return null
        val threadAddr = CharPrintProof.address(thread.address)
        if (thread.width != 4 || !TargetAbi.isThreadEntry(threadAddr.first) || threadAddr.second <= 0) return null
        if (ownerStores.single { it !== owner }.value.let(::constant) != 0L) return null
        // The thread loaded for the owner must be exactly the one passed to the
        // same invocation's interrupted-I/O handler, after decompression.
        val interrupt = group.singleOrNull { name(it.second.site) == "java.lang.Thread.interrupt" } ?: return null
        val t = root(interrupt.second.site.env[abi.intArg(0)] ?: return null) as? Expr.Binary ?: return null
        if (t.op != BinOp.ADD || !TargetAbi.isHeapBaseEntry(root(t.a))) return null
        val mul = root(t.b) as? Expr.Binary ?: return null
        if (mul.op != BinOp.MUL || constant(mul.b) != 8L || CharPrintProof.low(mul.a, 4) != thread) return null
        return Plan(selected, listOf(args[0], Expr.Trunc(character.value, 2)), onString.toSet() + character.stores + lockStores)
    }
}
