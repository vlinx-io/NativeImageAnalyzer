package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.NativeImageAnalyzer
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization

/**
 * 新核心的覆盖率统计：对每个二进制里 main 所在类的全部已编译方法构建 SSA，
 * 输出不支持的指令。只读，不产生反编译结果。
 *
 *   java -cp analyzer.jar io.vlinx.image.analyzer.core.CoreCli <binary>...
 */
object CoreCli {
    @JvmStatic
    fun main(args: Array<String>) {
        val dump = args.contains("--dump")
        if (args.contains("--insns")) {
            // --insns <binary> <方法名子串>：列出该方法控制流图里的指令
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            val mapping = binary.svmMapping()
            mapping.getMethodInfo(binary.getJavaMainAddr())   // 触发方法表构建
            for ((addr, info) in mapping.getMappedMethods()) if (info.qualifiedName.contains(args[2])) {
                println("METHOD 0x${addr.toString(16)} ${info.qualifiedName}")
                val flow = NativeStaticInitialization.graph(binary, addr) ?: run {
                    // 图建不出：直接反汇编，列出写入效果没建模的指令
                    val end = mapping.getNextMethodAddr(addr)
                    val arm64 = binary.getArch() == "aarch64"
                    binary.getCapstone().disasm(binary.readMemory(addr, (end - addr).toInt()), addr).forEach { i ->
                        val unmodeled = io.vlinx.image.analyzer.ir1.analysis.InsnWriteEffects.of(i.mnemonic, i.opStr, arm64) == null
                        if (unmodeled || System.getenv("NIA_INSNS_ALL") == "1")
                            println("  ${if (unmodeled) "UNMODELED " else ""}0x${i.address.toString(16)} ${i.mnemonic} ${i.opStr}")
                    }
                    null
                } ?: continue
                for (i in flow.instructions.values.sortedBy { it.address }) println("  0x${i.address.toString(16)} ${i.mnemonic} ${i.operands}")
            }
            return
        }
        if (args.contains("--heap")) {
            // --heap <binary> <偏移(十六进制)>...：对象类名与前 16 个 int
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            for (h in args.drop(2)) {
                val off = h.removePrefix("0x").toLong(16)
                println("HEAP 0x${off.toString(16)} ${binary.heapObjectClassName(off)} " + (0 until 16).joinToString(" ") { i -> "%08x".format(binary.readIntFromHeap(off + 4L * i)) })
            }
            return
        }
        if (args.contains("--refmap")) {
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            val mapping = binary.svmMapping()
            mapping.getMethodInfo(binary.getJavaMainAddr())
            for (a in args.drop(2)) println("REFMAP $a ${mapping.stackReferencesAt(a.removePrefix("0x").toLong(16))?.map { "0x" + it.first.toString(16) + (if (it.second) "c" else "") }}")
            return
        }
        if (args.contains("--name")) {
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            val mapping = binary.svmMapping()
            mapping.getMethodInfo(binary.getJavaMainAddr())
            for (a in args.drop(2)) println("NAME $a ${mapping.getMethodName(a.removePrefix("0x").toLong(16))}")
            return
        }
        if (args.contains("--ip")) {
            // --ip <binary> <方法名子串>：方法范围内带异常处理偏移的 IP 表项
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            val mapping = binary.svmMapping()
            mapping.getMethodInfo(binary.getJavaMainAddr())
            val m = mapping.getMappedMethods().values.first { it.qualifiedName.contains(args[2]) }
            val end = mapping.getNextMethodAddr(m.address)
            for (e in mapping.getAllIPEntries()) if (e.absoluteAddress in m.address until end && e.exceptionOffset != 0)
                println("IP 0x${e.absoluteAddress.toString(16)} handler 0x${(e.absoluteAddress + e.exceptionOffset).toString(16)}")
            return
        }
        if (args.contains("--types")) {
            // --types <binary>：用户类型的 hub 事实
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            binary.svmMapping().getMethodInfo(binary.getJavaMainAddr())
            val hubs = Hubs.of(binary)
            for (name in listOf("java.lang.Object", "java.lang.String", "java.lang.Runnable", "java.lang.Number", "java.lang.Enum")) {
                println("JDK $name hub=0x${hubs.hub(name)?.offset?.toString(16)} layout-interface=${hubs.isInterface(name)} abstract=${hubs.isAbstract(name)} size=${hubs.instanceSize(name)} mod=${hubs.modifiers(name)?.let { Integer.toHexString(it) }}")
            }
            for (h in listOf("java.lang.Object").mapNotNull(hubs::hub).flatMap { hubs.subtypes(it.name) }.filter { hubs.isUser(it.name) }.sortedBy { it.name })
                println("USER ${h.name} hub=0x${h.offset.toString(16)} super=${h.superName} ifaces=${h.interfaces} interface=${hubs.isInterface(h.name)} abstract=${hubs.isAbstract(h.name)} size=${hubs.instanceSize(h.name)} mod=${hubs.modifiers(h.name)?.let { Integer.toHexString(it) }}")
                    .also { val m = binary.svmMapping(); for ((o, a) in hubs.vtable(h)) println("    vtable +0x${o.toString(16)} ${m.getMethodInfo(a)?.qualifiedName}") }
            return
        }
        if (args.contains("--hub")) {
            // --hub <binary> <偏移(十六进制)> [字节数]：按 8 字节列出，指向方法入口的值标出方法名
            val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(args[1])
            val mapping = binary.svmMapping()
            mapping.getMethodInfo(binary.getJavaMainAddr())
            val off = args[2].removePrefix("0x").toLong(16)
            val n = args.getOrNull(3)?.toInt() ?: 0x200
            println("HUB 0x${off.toString(16)} ${binary.heapObjectClassName(off)} ${binary.resolveClassNameFromHubOffset(off)}")
            val bytes = binary.readHeapBytes(off, n)
            for (i in 0 until n / 8) {
                var v = 0L
                for (k in 0 until 8) v = v or ((bytes[8 * i + k].toLong() and 0xff) shl (8 * k))
                val nv = binary.normalizeCodePointer(v)
                println("  +0x%03x %016x %s".format(8 * i, v, mapping.getMethodInfo(nv)?.takeIf { it.address == nv }?.qualifiedName ?: ""))
            }
            return
        }
        if (args.contains("--frames")) {
            // --frames <binary> [方法名子串]：默认 main
            val filter = args.filter { !it.startsWith("--") }.getOrNull(1)
            for (path in args.filter { !it.startsWith("--") }.take(1)) {
                val binary = NativeImageAnalyzer.detectArchAndCreateBinaryFile(path)
                val mapping = binary.svmMapping()
                val main = if (filter == null) binary.getJavaMainAddr() else { mapping.getMethodInfo(binary.getJavaMainAddr()); mapping.getMappedMethods().values.first { it.qualifiedName.contains(filter) }.address }
                val end = mapping.getNextMethodAddr(main)
                for ((ip, st) in mapping.getAllInlineContextsForRange(main, end))
                    println("FRAME 0x${ip.toString(16)} " + st.joinToString(" <- ") { "${it.qualifiedName}:${it.sourceLineNumber}@${it.bci}" })
            }
            return
        }
        val missing = HashMap<String, Int>()
        var methods = 0; var complete = 0
        for (path in args.filter { it != "--dump" }) {
            val binary = try { NativeImageAnalyzer.detectArchAndCreateBinaryFile(path) } catch (t: Throwable) {
                println("ERROR $path: ${t.message}"); continue }
            TargetAbi.withAbi(TargetAbi.of(binary)) {
            val mapping = binary.svmMapping()
            val main = binary.getJavaMainAddr()
            val owner = mapping.getMethodInfo(main)?.className
            val targets = mapping.getMappedMethods().values.filter { it.address == main || owner != null && it.className == owner }
            for (info in targets.sortedBy { it.address }) {
                methods++
                val flow = NativeStaticInitialization.graph(binary, info.address)
                if (flow == null) { println("NOGRAPH $path ${info.qualifiedName}"); missing.merge("<no graph>", 1, Int::plus); continue }
                val abi = TargetAbi.of(binary)
                val ssa = try { SsaBuilder(flow, abi).build() } catch (t: Throwable) {
                    println("FAIL $path ${info.qualifiedName}: ${t.javaClass.simpleName} ${t.message}"); missing.merge("<exception>", 1, Int::plus); continue }
                if (ssa.unsupported.isEmpty()) complete++
                if (dump) {
                    println("DUMP ${info.qualifiedName}\n" + ssa.dump())
                    for (b in ssa.blocks.values) for (st in b.stmts) if (st is Stmt.Call) {
                        val stack = mapping.getInlineStack(flow.abi.callReturnIp(st.site, flow))?.joinToString(" <- ") { "${it.qualifiedName}:${it.sourceLineNumber}" }
                        println("CALL 0x${st.address.toString(16)} ${st.site.target?.let(mapping::getMethodName)} [$stack]")
                    }
                }
                for (u in ssa.unsupported) missing.merge(u.substringAfter(' ').substringBefore(' ').ifBlank { u }, 1, Int::plus)
                println("${if (ssa.unsupported.isEmpty()) "OK" else "PARTIAL"} ${path.substringAfterLast('/')} ${info.qualifiedName} blocks=${ssa.blocks.size} values=${ssa.values.size}" +
                    if (ssa.unsupported.isEmpty()) "" else " unsupported=${ssa.unsupported.take(5)}")
            }
            }
        }
        println("SUMMARY methods=$methods complete=$complete")
        for ((k, v) in missing.entries.sortedByDescending { it.value }) println("MISSING $v $k")
    }
}
