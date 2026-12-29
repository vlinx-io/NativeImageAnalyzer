package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeStackFrame
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Full entry pointers saved in object-root slots at native safepoints. The
 * callback excludes derived pointers; compressed slots require a separate proof.
 * SSA stack slots are relative to RSP, so only a single proved frame position is
 * accepted. Stack aliases and escaping stack addresses invalidate this proof. */
internal object EntryGcReferences {
    fun prove(flow: NativeValueFlow, ssa: SsaFunction,
              abi: TargetAbi = ssa.abi,
              objectRoots: (Long) -> List<Pair<Long, Boolean>>?): Set<Loc> {
        if (ssa.unsupported.isNotEmpty()) return emptySet()
        val registers = abi.javaIntParams
        val entries = abi.intParamLocs.toHashSet<Loc>()
        val spReg = abi.stackPtrReg
        val spExpr = "[$spReg]"
        val frame = NativeStackFrame(flow)
        val positions = hashSetOf<Long>()
        for (insn in flow.instructions.values) {
            if (insn.op in setOf("push", "pop", "pushfq", "popfq", "enter", "leave")) return emptySet()
            // AArch64 frame-link save/restore (`stp/ldp x29, x30, [sp, ...]`) may execute before
            // `mov sp, x8` allocates the frame and is not a Java stack-slot access.
            if (insn.arm64 && (insn.op == "stp" || insn.op == "ldp") && insn.args.size >= 3 &&
                insn.args[0] in setOf("x29", "fp") && insn.args[1] in setOf("x30", "lr") &&
                insn.args[2].contains("[sp")) continue
            if (NativeValueFlow.isCall(insn) && registers.any { frame.address(insn.address, "[$it]") != null }) return emptySet()
            for (operand in insn.args) {
                val memory = if (insn.arm64) NativeValueFlow.arm64Memory(insn, operand) else NativeValueFlow.memory(operand)
                if (memory == null) continue
                if (memory.base == spReg) {
                    if (memory.index != null) return emptySet()
                    // LEA is not a slot read. Its aliases are checked at uses.
                    if (insn.op != "lea") positions.add(frame.address(insn.address, spExpr) ?: return emptySet())
                } else if (frame.address(insn.address, operand) != null) return emptySet()
            }
        }
        val position = positions.singleOrNull() ?: return emptySet()
        fun origins(value: Expr): Set<Loc> {
            val todo = ArrayDeque(listOf(value)); val seen = hashSetOf<SsaValue>(); val found = hashSetOf<Loc>()
            while (todo.isNotEmpty()) {
                val e = todo.removeLast()
                if (e.width != 8) return emptySet()
                when (e) {
                    is Expr.Entry -> if (e.loc in entries) found.add(e.loc) else return emptySet()
                    is Expr.Use -> if (seen.add(e.value)) {
                        val v = e.value
                        if (v.def != null) todo.add(v.def!!)
                        else todo.addAll(v.phiInputs?.values?.takeIf { it.isNotEmpty() } ?: return emptySet())
                    }
                    else -> return emptySet()
                }
            }
            return found
        }
        val result = hashSetOf<Loc>()
        for (block in ssa.blocks.values) for (call in block.stmts.filterIsInstance<Stmt.Call>()) {
            val insn = flow.instructions[call.address] ?: continue
            if (frame.address(call.address, spExpr) != position) continue
            val roots = objectRoots(call.address + insn.size) ?: continue
            for ((offset, compressed) in roots) {
                if (compressed || offset < 0) continue
                call.site.env[Loc.Slot(offset)]?.let { result.addAll(origins(it)) }
            }
        }
        return result
    }
}
