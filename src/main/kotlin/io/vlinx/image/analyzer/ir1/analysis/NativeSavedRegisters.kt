package io.vlinx.image.analyzer.ir1.analysis

/** Register identities restored by a save-all runtime stub's native epilogue.
 * The caller must independently identify the runtime contract; this is not a
 * System V callee-saved assumption for arbitrary Java calls.
 */
internal object NativeSavedRegisters {
    /** These foreign-call factories use StubCallingConvention in ImplicitExceptions. */
    fun isReturningExceptionFactory(name: String?): Boolean =
        name?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.create") == true

    /** ClassInitializationInfo.initialize (G21) / slowPath (G25) has @SubstrateForeignCallTarget(stubCallingConvention = true). */
    fun isClassInitialization(name: String?): Boolean =
        io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isClassInitialization(name)

    fun isPreservingRuntimeStub(name: String?): Boolean =
        NativeTailSafepoint.isPreservingStub(name) || isReturningExceptionFactory(name) || isClassInitialization(name)
    /** Safepoint exception dispatch switches to a thread-saved stack and IP.
     * It is a nonlocal unwind, not a normal return to the current caller.
     * Only use this model for an independently resolved save-all runtime stub.
     */
    fun normalInstructions(
        code: List<NativeValueFlow.Instruction>,
        abi: io.vlinx.image.analyzer.core.TargetAbi = io.vlinx.image.analyzer.core.TargetAbi.LINUX_AMD64
    ): List<NativeValueFlow.Instruction>? {
        if (abi.isAarch64) {
            return code.mapIndexed { index, insn ->
                if (!NativeValueFlow.isIndirectBranch(insn)) return@mapIndexed insn
                if (insn.op != "br" || index < 1) return null
                val ip = NativeValueFlow.register(insn.args.firstOrNull().orEmpty(), arm64 = true)?.name ?: return null
                val switch = code[index - 1]
                if (switch.op != "mov" || switch.args.firstOrNull() != "sp") return null
                val spReg = NativeValueFlow.register(switch.args.lastOrNull().orEmpty(), arm64 = true)?.name ?: return null
                if (spReg == ip) return null
                fun saved(register: String): Long? {
                    for (n in index - 2 downTo maxOf(0, index - 10)) {
                        val i = code[n]
                        if (NativeValueFlow.isCall(i) || NativeValueFlow.isUnconditionalJump(i) || NativeValueFlow.isConditionalBranch(i)) return null
                        if (register !in (InsnWriteEffects.of(i.mnemonic, i.operands, true)?.writes ?: return null)) continue
                        if (i.op in setOf("ldr", "ldur") && i.args.size == 2 && i.args[0] == register) {
                            val mem = NativeValueFlow.memory(i.args[1], arm64 = true, defaultBytes = 8) ?: return null
                            if (mem.base == abi.threadReg && mem.index == null) return mem.offset
                        }
                        if (i.op in setOf("ldp", "ldnp") && i.args.size == 3) {
                            val idx = if (i.args[0] == register) 0 else if (i.args[1] == register) 1 else return null
                            val mem = NativeValueFlow.memory(i.args[2], arm64 = true, defaultBytes = 8) ?: return null
                            if (mem.base == abi.threadReg && mem.index == null) return mem.offset + idx * 8L
                        }
                        return null
                    }
                    return null
                }
                val savedSp = saved(spReg) ?: return null
                val savedIp = saved(ip) ?: return null
                if (savedSp == savedIp) return null
                insn.copy(mnemonic = "brk", operands = "#0")
            }
        }
        return code.mapIndexed { index, insn ->
            if (!insn.op.startsWith("j") || NativeValueFlow.number(insn.args.first()) != null) return@mapIndexed insn
            if (insn.op != "jmp" || index < 1) return null
            val ip = NativeValueFlow.register(insn.args.first())?.name ?: return null
            val switch = code[index - 1]
            if (switch.op != "mov" || switch.args.first() != "rsp") return null
            val sp = NativeValueFlow.register(switch.args.last())?.name ?: return null
            if (sp == ip) return null
            fun saved(register: String): Long? {
                for (n in index - 2 downTo maxOf(0, index - 8)) {
                    val i = code[n]
                    if (i.op.startsWith("j") || i.op == "call") return null
                    if (register !in (InsnWriteEffects.of(i.mnemonic, i.operands, false)?.writes ?: return null)) continue
                    val mem = i.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return null
                    return mem.offset.takeIf { i.op == "mov" && i.args.first() == register && mem.base == "r15" && mem.index == null && mem.bytes == 8 }
                }
                return null
            }
            val savedSp = saved(sp) ?: return null
            val savedIp = saved(ip) ?: return null
            if (savedSp == savedIp) return null
            insn.copy(mnemonic = "ud2", operands = "")
        }
    }

    fun prove(flow: NativeValueFlow): Set<String> {
        val returns = flow.instructions.values.filter { it.op == "ret" }
        if (returns.isEmpty()) return emptySet()
        val frame = NativeStackFrame(flow)
        if (flow.abi.isAarch64) {
            if (returns.any { frame.address(it.address, "[sp]") != 0L }) return emptySet()
            val entry = flow.instructions.keys.minOrNull() ?: return emptySet()
            // Only instructions on a path to a normal `ret` can affect the save area observed at `ret`
            // (excludes terminating exception-unwind calls like `add x1, sp, #frame; bl unwindException`).
            val canReachReturn = HashSet<Long>()
            val retWork = ArrayDeque<Long>()
            for (r in returns) retWork.add(r.address)
            while (retWork.isNotEmpty()) {
                val cur = retWork.removeLast()
                if (!canReachReturn.add(cur)) continue
                flow.predecessors[cur]?.forEach(retWork::add)
            }
            // Reject conservatively if any return-reaching call receives a stack-derived pointer (callee could mutate our save area)
            // or if any return-reaching memory-writing instruction uses an indexed/unresolvable stack-derived base.
            data class StackStore(val at: Long, val start: Long, val end: Long, val savedReg: String?, val savedWidth: Int)
            val stackStores = ArrayList<StackStore>()
            val storeOps = setOf("str", "stur", "stlr", "strb", "sturb", "stlrb", "strh", "sturh", "stlrh", "stp", "stnp")
            for (insn in flow.instructions.values) {
                if (insn.address !in canReachReturn) continue
                if (NativeValueFlow.isCall(insn)) {
                    if (flow.abi.javaIntParams.any { frame.isStackRegister(insn.address, it) }) return emptySet()
                    continue
                }
                val op = insn.op
                val isStore = op in storeOps || op.startsWith("stxr") || op.startsWith("stlxr") ||
                    op.startsWith("cas") || op.startsWith("ldadd") || op.startsWith("swp") ||
                    op.startsWith("ldclr") || op.startsWith("ldset") || op.startsWith("ldeor")
                if (!isStore) continue
                val pair = op in setOf("stp", "stnp")
                val memArg = insn.args.firstOrNull { it.trim().startsWith("[") } ?: return emptySet()
                val mem = NativeValueFlow.arm64Memory(insn, memArg) ?: return emptySet()
                if (!frame.isStackRegister(insn.address, mem.base)) continue
                val baseAddr = frame.address(insn.address, memArg) ?: return emptySet()
                if (pair) {
                    val r0 = NativeValueFlow.register(insn.args.getOrNull(0).orEmpty(), arm64 = true)?.name
                    val r1 = NativeValueFlow.register(insn.args.getOrNull(1).orEmpty(), arm64 = true)?.name
                    val w = NativeValueFlow.arm64AccessWidth(op, insn.args.getOrNull(0).orEmpty())
                    stackStores.add(StackStore(insn.address, baseAddr, baseAddr + w, r0, w))
                    stackStores.add(StackStore(insn.address, baseAddr + w, baseAddr + 2L * w, r1, w))
                } else {
                    val r0 = if (op in setOf("str", "stur", "stlr"))
                        NativeValueFlow.register(insn.args.getOrNull(0).orEmpty(), arm64 = true)?.name else null
                    stackStores.add(StackStore(insn.address, baseAddr, baseAddr + mem.bytes, r0, mem.bytes))
                }
            }
            fun restoreOf(insn: NativeValueFlow.Instruction, reg: String): Pair<Long, Int>? {
                val op = insn.op
                if (op !in setOf("ldr", "ldur", "ldp", "ldnp")) return null
                val pair = op in setOf("ldp", "ldnp")
                val idx = when {
                    NativeValueFlow.register(insn.args.getOrNull(0).orEmpty(), arm64 = true)?.name == reg -> 0
                    pair && NativeValueFlow.register(insn.args.getOrNull(1).orEmpty(), arm64 = true)?.name == reg -> 1
                    else -> return null
                }
                val w = NativeValueFlow.arm64AccessWidth(op, insn.args[idx])
                val vector = reg.startsWith("v")
                if (vector && w !in setOf(8, 16)) return null
                if (!vector && w != 8) return null
                val memArg = insn.args.getOrNull(if (pair) 2 else 1) ?: return null
                val baseAddr = frame.address(insn.address, memArg) ?: return null
                return (baseAddr + idx * w.toLong()) to w
            }
            fun allPathsPassThrough(target: Long, barriers: Set<Long>): Boolean {
                val todo = ArrayDeque<Long>(); todo.add(target)
                val seen = HashSet<Long>()
                while (todo.isNotEmpty()) {
                    val cur = todo.removeLast()
                    if (!seen.add(cur)) continue
                    if (cur in barriers) continue
                    if (cur == entry) return false
                    val preds = flow.predecessors[cur].orEmpty()
                    if (preds.isEmpty()) return false
                    todo.addAll(preds)
                }
                return true
            }
            val candidates = (0..30).filter { it !in setOf(18, 27, 28, 29, 30) }.map { "x$it" } + (0..31).map { "v$it" }
            return candidates.filter { reg ->
                returns.all { ret ->
                    val definitions = flow.reaching(ret.address, NativeValueFlow.Location.Register(reg))
                    definitions.isNotEmpty() && definitions.all restore@{ at ->
                        if (at == Long.MIN_VALUE) return@restore true
                        val restore = flow.instructions[at] ?: return@restore false
                        val (restoreAddr, w) = restoreOf(restore, reg) ?: return@restore false
                        val restoreEnd = restoreAddr + w
                        val overlapping = stackStores.filter { it.start < restoreEnd && it.end > restoreAddr }
                        if (overlapping.isEmpty()) return@restore false
                        if (overlapping.any { s ->
                                s.start != restoreAddr || s.end != restoreEnd ||
                                    s.savedReg != reg || s.savedWidth != w ||
                                    flow.reaching(s.at, NativeValueFlow.Location.Register(reg)) != setOf(Long.MIN_VALUE)
                            }) return@restore false
                        allPathsPassThrough(at, overlapping.mapTo(HashSet()) { it.at })
                    }
                }
            }.toSet()
        }
        if (returns.any { frame.address(it.address, "[rsp]") != 0L }) return emptySet()
        return (setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13") + (0..15).map { "xmm$it" }).filter { reg ->
            val vector = reg.startsWith("xmm")
            val move = if(vector) setOf("movdqu","movdqa","movups","movaps","movupd","movapd",
                "vmovdqu","vmovdqa","vmovups","vmovaps","vmovupd","vmovapd") else setOf("mov")
            fun identity(text: String) = if (vector) NativeValueFlow.register(text)?.name == reg else text == reg
            returns.all { ret ->
                val definitions = flow.reaching(ret.address, NativeValueFlow.Location.Register(reg))
                definitions.isNotEmpty() && definitions.all restore@{ at ->
                    val restore = flow.instructions[at] ?: return@restore false
                    if (restore.op !in move || !identity(restore.args[0])) return@restore false
                    val slot = NativeValueFlow.stack(restore.args.last())?.takeIf { if (vector) it.bytes in setOf(16,32,64) else it.bytes == 8 } ?: return@restore false
                    val stores = flow.reaching(at, slot)
                    stores.isNotEmpty() && stores.all save@{ stored ->
                        val save = flow.instructions[stored] ?: return@save false
                        save.op in move && NativeValueFlow.stack(save.args[0]) == slot && identity(save.args.last()) &&
                            frame.address(save.address, save.args[0]) == frame.address(at, restore.args.last()) &&
                            flow.reaching(stored, NativeValueFlow.Location.Register(reg)) == setOf(Long.MIN_VALUE)
                    }
                }
            }
        }.toSet()
    }
}
