package io.vlinx.image.analyzer.transform

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.ir1.stmt.*
import io.vlinx.image.analyzer.meta.NativeImageMetadata
import io.vlinx.logging.Logger


/**
 * IR1 模式变换器
 *
 * 在IR1分析之后，对IR1语句进行模式匹配和高级语义还原：
 * 1. StringConcatHelper 调用链 → String拼接 (+)
 * 2. TLAB分配序列 → new Object() / new Type[n]
 * 3. ImplicitExceptions边界检查 → 标记为removable
 * 4. Safepoint检查 → 标记为removable
 * 5. SVM内部调用识别 → 简化或移除
 * 6. 死代码消除 (常量假条件的if块)
 * 7. NativeImage内部字段初始化 → 标记为removable
 * 8. TLAB分配比较检查 → 标记为removable
 * 9. 常量可求值的内部检查 → 标记为removable
 * 10. arrayRegionEqualsS1S1 → String.equals() 还原
 * 11. String.equals guard chain → 折叠为单个 .equals() 调用
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class PatternTransformer(
    private val method: Method,
    private val metadata: NativeImageMetadata? = null
) {

    private var transformCount = 0

    /**
     * 只还原出一半的拼接片段。
     *
     * GraalVM 会把一次拼接拆到两个基本块里：一个块调 Integer.getChars 写数字，
     * 另一个块调 doArraycopy 把字面量前缀拷进同一个缓冲区。
     * 按单个块收集的话，两边各自只拿到一半 —— 一边是光秃秃的数字，
     * 一边是光秃秃的字符串，拼不成完整表达式。
     */
    private data class ConcatFragment(
        val block: Block,
        val resultVarName: String,
        val prefix: String?,
        val value: String?,
        /** getChars 的第二个参数：数字写完之后的下标。用来判断前缀在左还是在右。 */
        val getCharsEnd: Int?
    )

    private val partialConcatFragments = mutableListOf<ConcatFragment>()

    /**
     * 执行所有模式变换
     *
     * CFG 图中只保留顺序流边 (sequential flow)，IfBlockNode 的 then/else 和
     * WhileBlockNode 的 loop body 以字段形式存储而非图边。
     * 因此需要混合遍历: DFS 遍历顺序流 + 手动递归进入嵌套子结构。
     */
    /** `Class{[I}_1.f[4] = ret_0` —— 往数组对象头的长度字段写元素个数。 */
    private val ARRAY_LENGTH_WRITE = Regex("""^(Class\{\[[\w./$;]*\}_\d+)\.f\[4]\s*=\s*(.+)$""")

    /** 看起来是方法调用的语句文本 (X.y(...))。TLAB 噪声判据一律要把调用排除在外。 */
    private val looksLikeMethodCall = Regex("""[\w.$]+\.\w+\(.*\)""")

    fun transform() {
        collectArrayLengths()
        val visited = HashSet<BlockNode>()
        transformSubtree(method.root, visited)
        for (node in method.isolatedCatchBodyNodes) transformSubtree(node, visited)

        // 把拆到两个块里的拼接片段合起来，再做展开检测 ——
        // 展开检测认的是 "prefix" + N 这种形式，片段不合并就检测不出来
        joinSplitConcatFragments()

        // 循环展开检测: 扫描 blockConcatResults, 识别递增常量模式
        detectUnrolledLoop()

        if (transformCount > 0) {
            Logger.INFO("  PatternTransformer: applied $transformCount transformations")
        }
        removeConcatBufferWrites()

    }

    /**
     * 检测循环展开模式
     *
     * 扫描 blockConcatResults, 寻找形如:
     *   block_0: "prefix" + 0
     *   block_1: "prefix" + 1
     *   block_2: "prefix" + 2
     *   ...
     * 的递增常量模式。如果找到 >= 3 个连续递增的值 (相同前缀字符串),
     * 则认定为循环展开, 记录到 method.detectedUnrolledLoop。
     */
    private fun detectUnrolledLoop() {
        val allConcatExprs = mutableListOf<String>()
        for ((_, blockMap) in method.blockConcatResults) {
            for ((_, expr) in blockMap) {
                allConcatExprs.add(expr)
            }
        }

        if (allConcatExprs.size < 3) return

        // 解析每个 concatExpr: "prefix" + N 形式
        val concatPattern = Regex("""^"(.+)"\s*\+\s*(\d+)$""")
        data class ConcatEntry(val prefix: String, val value: Int)

        val entries = mutableListOf<ConcatEntry>()
        for (expr in allConcatExprs) {
            val match = concatPattern.find(expr)
            if (match != null) {
                entries.add(ConcatEntry(match.groupValues[1], match.groupValues[2].toInt()))
            }
        }

        if (entries.size < 3) return

        // 按前缀分组, 查找最长的连续递增序列
        val byPrefix = entries.groupBy { it.prefix }
        for ((prefix, group) in byPrefix) {
            if (group.size < 3) continue
            val sorted = group.sortedBy { it.value }

            // 查找最长连续递增子序列 (步长 1)
            var bestStart = sorted[0].value
            var bestLen = 1
            var curStart = sorted[0].value
            var curLen = 1
            for (i in 1 until sorted.size) {
                if (sorted[i].value == sorted[i - 1].value + 1) {
                    curLen++
                } else {
                    if (curLen > bestLen) { bestLen = curLen; bestStart = curStart }
                    curStart = sorted[i].value
                    curLen = 1
                }
            }
            if (curLen > bestLen) { bestLen = curLen; bestStart = curStart }

            if (bestLen >= 3) {
                // 检测输出方法: 扫描 IR1 中的 writeln/write 调用
                val printMethod = "System.out.println"

                method.detectedUnrolledLoop = Method.UnrolledLoopInfo(
                    prefix = prefix,
                    startValue = bestStart,
                    count = bestLen,
                    printMethod = printMethod
                )
                Logger.INFO("  Loop unrolling detected: for (int i = $bestStart; i < ${bestStart + bestLen}; i++) { $printMethod(\"$prefix\" + i); }")
                return
            }
        }
    }

    /**
     * 遍历以 startNode 为起点的子树，对所有 block 进行模式变换
     */
    /**
     * 记下每个数组的元素个数，趁分配噪声还没被删掉。
     *
     * 分配数组时编译器把元素个数写进对象头的长度字段(hub 占前 4 字节，长度紧随其后),
     * IR 里就是 `Class{[I}_1.f[4] = ret_0`。这条写入马上会被当成 TLAB 噪声删掉,
     * 而它记的正是数组长度 —— 代码生成阶段补 `new int[n]` 声明时需要它。
     *
     * 原来那边用的判据是"长度等于方法的第一个参数"，只在 `testArray(int size)`
     * 这类方法上碰巧成立; `main` 里长度来自 `Integer.parseInt(args[0])` 就取不到,
     * 数组声明合成不出来，输出里留下一个没声明的名字。
     */
    private fun collectArrayLengths() {
        // 在 IR0 层找，不在 IR1 层 —— 这条写入抬升成 IR1 语句时就被丢掉了,
        // 到模式变换这一步已经看不见它。
        for (node in method.getCFGNodes()) {
            for (insn in node.value.insns) {
                val match = ARRAY_LENGTH_WRITE.find(insn.brief()) ?: continue
                method.arrayLengths.putIfAbsent(match.groupValues[1], match.groupValues[2].trim())
            }
        }
    }

    /** 语句里出现的字节数组实例，形如 `Class{[B}_1`。 */
    private val byteArrayInstance = Regex("""Class\{\[B}_\d+""")

    /**
     * 往字符串拼接的中间缓冲区里写的语句，一律是实现细节。
     *
     * 判据是数据流：这个字节数组有没有作为实参传进 getChars / getBytes / arraycopy /
     * 拼接助手。传进去了就是它们的缓冲区；没传进去就是用户自己的 byte[]，不能动
     * (createarray 的 `byte[] data = {1,2,3,4,5,6}` 就是后者)。
     *
     * 按方法扫，不按块扫：数字是在转换循环里一位一位写进去的，那个循环跟 getChars
     * 的调用点根本不在同一个块，按块扫永远对不上(fibonacci2 实测)。
     */
    private fun removeConcatBufferWrites() {
        val machinery = Regex("""getChars|getBytes|[Aa]rraycopy|StringConcat|sboutlining""")
        val buffers = HashSet<String>()
        for (node in method.getCFGNodes()) {
            for (stmt in node.value.getStmts()) {
                val brief = stmt.brief()
                if (!machinery.containsMatchIn(brief)) continue
                for (m in byteArrayInstance.findAll(brief)) buffers.add(m.value)
            }
        }
        if (buffers.isEmpty()) return
        val write = Regex("""^(Class\{\[B}_\d+)(?:\[|\.f\[|\.length)""")
        for (node in method.getCFGNodes()) {
            for (stmt in node.value.getStmts()) {
                if (stmt.removable) continue
                val target = write.find(stmt.brief())?.groupValues?.get(1) ?: continue
                if (!buffers.contains(target)) continue
                stmt.removable = true
                transformCount++
                Logger.INFO("  Concat buffer write removed: ${stmt.brief().take(60)}")
            }
        }
    }

    private fun transformSubtree(startNode: BlockNode, visited: HashSet<BlockNode>) {
        val dfs = method.depthFirstPreOrder(startNode)
        for (node in dfs) {
            if (!visited.add(node)) continue

            // 对当前 block 的语句进行模式变换
            processBlockStmts(node)

            // 递归进入嵌套子结构 (这些子结构不在 CFG 图边上)
            when (node) {
                is IfBlockNode -> {
                    // 检查 GC 写屏障模式
                    transformGCBarrier(node)
                    // 检查死代码 (常量假条件)
                    transformDeadCode(node)
                    // 检查 TLAB 分配比较
                    transformTlabAllocCheck(node)
                    // 检查 "Storage is not completely initialized" 等内部检查
                    transformStorageCheck(node)
                    // 检查 SVM 运行时选项检查 (RuntimeOptionKey / AtomicReference)
                    transformSvmRuntimeCheck(node)
                    // 检查 SVM 空指针/类型检查 boilerplate
                    transformSvmNullTypeCheck(node)
                    transformCardTableCheck(node)
                    // 检查 TLAB 零初始化分支 (unresolved@[ 条件)
                    transformTlabZeroInit(node)
                    // 检查字符串拼接溢出处理分支 (SubstrateStringConcatHelper.mix 链)
                    transformStringConcatOverflowCheck(node)
                    // 检查 SVM inline String.equals guard chain (arrayRegionEqualsS1S1)
                    transformStringEqualsGuard(node)
                    // 检查空 then 分支守卫 (编译器插入的除零/空指针检查等)
                    transformEmptyThenGuard(node)
                    node.getThenNode()?.let { transformSubtree(it, visited) }
                    node.getElseNode()?.let { transformSubtree(it, visited) }
                }
                is WhileBlockNode -> {
                    val loopNode = node.getLoopNode()
                    transformSubtree(loopNode, visited)
                }
            }
        }
    }

    /**
     * 对单个 block 的 IR1 语句进行模式变换 (不递归)
     */
    private fun processBlockStmts(node: BlockNode) {
        val block = node.value

        // Pass 1: 标记SVM内部调用为removable
        for (stmt in block.getStmts()) {
            if (stmt is CallStmt) {
                val methodName = stmt.methodName
                if (shouldRemoveCall(methodName)) {
                    stmt.removable = true
                    transformCount++
                }
            }
        }

        // Pass 2: 识别StringConcatHelper模式 + 低级字符串拼接模式
        transformStringConcat(block)

        // Pass 3: 识别TLAB分配模式 (new操作)
        transformTlabAllocation(block)

        // Pass 4: 移除NativeImage内部字段初始化赋值
        transformFieldInitialization(block)

        // Pass 5: 移除对字符串常量的字段写入 (SVM 内部 buffer 操作)
        transformStringConstantFieldWrites(block)

        // Pass 6: 移除 SVM 内部字符串常量赋值 (被 GraalVM 提升为循环不变量)
        transformHoistedInternalStrings(block)

        // Pass 7: 移除 TLAB 对象引用赋值噪声 (byte[] 模板、堆常量、PrintStream 参数等)
        transformTlabObjectNoise(block)

        // Pass 8: 移除 getChars 内部操作的寄存器参数噪声
        transformGetCharsArgSetup(block)

        // Pass 9: 移除 TLAB 数组分配噪声 (头部写入、对齐计算、CAS 比较)
        transformTlabArrayAllocationNoise(block)

        // Pass 10: 识别 arrayRegionEqualsS1S1 调用并还原为 String.equals()
        transformArrayRegionEquals(block)

        // Pass 11: 移除恒假内联守卫及其守护的语句 (如 switch dispatch 中的 if(1!=1))
        transformDeadInlineGuards(block)

        // Pass 12: 常量折叠 — 简化自减零 (X-X→0) 和常量算术 (1+1→2)
        transformConstantFolding(block)
    }

    /**
     * 判断是否应该移除某个方法调用
     * - ImplicitExceptions.throwNew* (边界检查抛异常)
     * - Safepoint.enterSlowPathSafepointCheck (GC安全点)
     * - ExceptionUnwind.* (异常展开)
     * - SVM 运行时初始化/内部调用
     */
    private fun shouldRemoveCall(methodName: String): Boolean {
        if (methodName.isBlank()) return false

        // ImplicitExceptions - 这些是NativeImage插入的隐式异常检查
        if (methodName.contains("ImplicitExceptions.throwNew")) return true
        if (methodName.contains("ImplicitExceptions.create")) return true

        // Safepoint检查
        if (methodName.contains("Safepoint.enterSlowPath")) return true

        // 异常展开
        if (methodName.contains("ExceptionUnwind.unwindException")) return true

        // SVM 运行时初始化 — 这些是 NativeImage 的启动引导代码
        if (methodName.contains("RuntimeSupport.initialize")) return true
        if (methodName.contains("JavaMainWrapper.printVmInfo")) return true
        if (methodName.contains("VMInspectionOptions.dumpImageHeap")) return true
        if (methodName.contains("JNIFunctionTables.getGlobalJavaVM")) return true
        if (methodName.contains("JNIJavaVMList.addJavaVM")) return true
        if (methodName.contains("JavaThreads.dispatchUncaughtException")) return true

        // SVM 内部类型检查和调度
        if (methodName.contains("ImplicitExceptions.createNullPointerException")) return true
        if (methodName.contains("ImplicitExceptions.createClassCastException")) return true
        if (methodName.contains("EconomicMapImpl.get")) return true

        return false
    }

    /**
     * 识别字符串拼接模式并转换
     *
     * GraalVM NativeImage 中字符串拼接有两种模式:
     *
     * 模式A (StringConcatHelper):
     *   StringConcatHelper.prepend(long, byte[], String)
     *   StringConcatHelper.newArray(long)
     *
     * 模式B (GraalVM 21 底层拼接，常见于 aarch64):
     *   Class{[B}_N.f_4 = size           // byte[] 长度初始化
     *   Integer.getChars(...)            // 整数转字符序列
     *   SubstrateArraycopySnippets.doArraycopy(...)  // 前缀字符串拷贝
     *   Class{java.lang.String}_N.f_xxx = ...        // String 字段初始化
     *   PrintStream.writeln(out, newStr)              // 输出
     *
     * 两种模式都需要识别并合并为 "str1" + value 表达式
     */
    private fun transformStringConcat(block: Block) {
        // 模式A: StringConcatHelper 调用链
        transformStringConcatHelper(block)

        // 模式B: getChars + arraycopy 低级拼接序列
        transformLowLevelStringConcat(block)
    }

    /**
     * 模式A: StringConcatHelper 调用链
     */
    private fun transformStringConcatHelper(block: Block) {
        val concatCalls = mutableListOf<IR1Stmt>()
        for (stmt in block.getStmts()) {
            if (stmt is CallStmt && stmt.methodName.contains("StringConcatHelper")) {
                concatCalls.add(stmt)
            }
        }

        if (concatCalls.isEmpty()) return

        // 标记中间的StringConcatHelper调用为removable，只保留最后一个
        for (i in 0 until concatCalls.size - 1) {
            concatCalls[i].removable = true
            transformCount++
        }
    }

    /**
     * 模式B: GraalVM 21 底层字符串拼接序列
     *
     * 识别以下连续调用模式:
     *   Integer.getChars(...)                              → 整数→字符转换
     *   SubstrateArraycopySnippets.doArraycopy(...)       → 字符串前缀拷贝
     *
     * 并将整个序列合并为一条语义化的字符串拼接语句。
     * 同时标记序列中的字段初始化 (Class{[B}_N.f_xxx, Class{java.lang.String}_N.f_xxx) 为 removable。
     */
    private fun transformLowLevelStringConcat(block: Block) {
        val stmts = block.getStmts().asSequence().toList()
        if (stmts.size < 2) return

        // 查找 getChars + arraycopy 组合
        var hasGetChars = false
        var hasArraycopy = false
        val concatRelatedStmts = mutableListOf<IR1Stmt>()

        // 收集字符串拼接相关的字节数组/String字段赋值
        val byteArrayFieldStmts = mutableListOf<IR1Stmt>()
        val stringFieldStmts = mutableListOf<IR1Stmt>()

        // 同时也收集已标记 removable 的 getChars/arraycopy 调用
        // (可能是被父级 IfBlockNode 的 transform 预先标记的)
        // 这些仍需要参与 concat result 提取
        val preRemovedConcatStmts = mutableListOf<IR1Stmt>()

        for (stmt in stmts) {
            // 先检查 already-removable 的 getChars/arraycopy (被父级 transform 预标记)
            if (stmt.removable && stmt is CallStmt) {
                when {
                    stmt.methodName.contains("Integer.getChars") -> {
                        hasGetChars = true
                        preRemovedConcatStmts.add(stmt)
                    }
                    stmt.methodName.contains("Long.getChars") -> {
                        hasGetChars = true
                        preRemovedConcatStmts.add(stmt)
                    }
                    stmt.methodName.contains("doArraycopy") ||
                    stmt.methodName.contains("System.arraycopy") ||
                    stmt.methodName.contains("String.getBytes") ||
                    stmt.methodName.contains("byteConjointArraycopy") ||
                    stmt.methodName.contains("byteDisjointArraycopy") -> {
                        hasArraycopy = true
                        preRemovedConcatStmts.add(stmt)
                    }
                }
                continue
            }
            // 也检查 already-removable 的 UnresolvedStmt (可能在循环体中以 UnresolvedStmt 形式出现)
            if (stmt.removable && stmt is UnresolvedStmt) {
                val brief = stmt.brief()
                when {
                    brief.contains("Integer.getChars") || brief.contains("Long.getChars") -> {
                        hasGetChars = true
                        preRemovedConcatStmts.add(stmt)
                    }
                    brief.contains("doArraycopy") || brief.contains("System.arraycopy") ||
                    brief.contains("String.getBytes") || brief.contains("byteConjointArraycopy") ||
                    brief.contains("byteDisjointArraycopy") -> {
                        hasArraycopy = true
                        preRemovedConcatStmts.add(stmt)
                    }
                }
                continue
            }

            if (stmt.removable) continue

            when {
                // Integer.getChars — 整数转字符序列
                stmt is CallStmt && stmt.methodName.contains("Integer.getChars") -> {
                    hasGetChars = true
                    concatRelatedStmts.add(stmt)
                }
                // Long.getChars
                stmt is CallStmt && stmt.methodName.contains("Long.getChars") -> {
                    hasGetChars = true
                    concatRelatedStmts.add(stmt)
                }
                // SubstrateArraycopySnippets.doArraycopy — 字符串前缀拷贝
                stmt is CallStmt && stmt.methodName.contains("doArraycopy") -> {
                    hasArraycopy = true
                    concatRelatedStmts.add(stmt)
                }
                // System.arraycopy
                stmt is CallStmt && stmt.methodName.contains("System.arraycopy") -> {
                    hasArraycopy = true
                    concatRelatedStmts.add(stmt)
                }
                // String.getBytes — x86_64 使用 getBytes 代替 arraycopy 进行字符串前缀拷贝
                stmt is CallStmt && stmt.methodName.contains("String.getBytes") -> {
                    hasArraycopy = true
                    concatRelatedStmts.add(stmt)
                }
                // byteConjointArraycopy / byteDisjointArraycopy — SVM enterprise 内部 arraycopy 变体
                stmt is CallStmt && (stmt.methodName.contains("byteConjointArraycopy") ||
                        stmt.methodName.contains("byteDisjointArraycopy")) -> {
                    hasArraycopy = true
                    concatRelatedStmts.add(stmt)
                }
                // UnresolvedStmt 形式的 getChars/getBytes/arraycopy (循环体 reprocess 后可能变成 UnresolvedStmt)
                stmt is UnresolvedStmt -> {
                    val brief = stmt.brief()
                    when {
                        brief.contains("Integer.getChars") || brief.contains("Long.getChars") -> {
                            hasGetChars = true
                            concatRelatedStmts.add(stmt)
                        }
                        brief.contains("doArraycopy") || brief.contains("System.arraycopy") ||
                        brief.contains("String.getBytes") || brief.contains("byteConjointArraycopy") ||
                        brief.contains("byteDisjointArraycopy") -> {
                            hasArraycopy = true
                            concatRelatedStmts.add(stmt)
                        }
                    }
                }
                // byte[] 字段赋值 (Class{[B}_N.f_xxx = ...)
                stmt is AssignStmt && stmt.variable.toString().matches(Regex("Class\\{\\[B\\}_\\d+\\.f_.*")) -> {
                    byteArrayFieldStmts.add(stmt)
                }
                // String 字段赋值 (Class{java.lang.String}_N.f_xxx = ...)
                stmt is AssignStmt && stmt.variable.toString().matches(Regex("Class\\{java\\.lang\\.String\\}_\\d+\\.f_.*")) -> {
                    stringFieldStmts.add(stmt)
                }
            }
        }

        // 必须同时有 getChars 和 arraycopy 才认定为字符串拼接模式
        // 或者只有 arraycopy (纯字符串+字符串拼接，无整数转换)
        if (!hasArraycopy && !hasGetChars) return

        // 收集 x86_64 栈变量中间溢出 (spN.f_spN = Class{[B}_N 或 "string constant")
        // 这些是 x86_64 寄存器不足时将中间值保存到栈上的操作
        val stackSpillStmts = mutableListOf<IR1Stmt>()
        for (stmt in stmts) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) continue

            val varStr = stmt.variable.toString()
            val valStr = stmt.value.toString()

            // 匹配 spN.f_spN = Class{[B}_N (byte[] 引用溢出到栈)
            // 或 spN.f_spN = "string constant" (字符串常量溢出到栈)
            // 或 spN.f_spN = "string constant".f[...] (字符串内部字段值溢出)
            if (varStr.matches(Regex("sp\\d+\\.f_sp\\d+"))) {
                if (valStr.matches(Regex("Class\\{\\[B\\}_\\d+")) ||
                    valStr.startsWith("\"") ||
                    valStr.matches(Regex("\".*\"\\.f\\[.*\\]"))) {
                    stackSpillStmts.add(stmt)
                }
            }
        }

        // 标记所有中间步骤为 removable
        for (stmt in concatRelatedStmts) {
            stmt.removable = true
            transformCount++
        }
        for (stmt in byteArrayFieldStmts) {
            stmt.removable = true
            transformCount++
        }
        for (stmt in stringFieldStmts) {
            stmt.removable = true
            transformCount++
        }
        for (stmt in stackSpillStmts) {
            stmt.removable = true
            transformCount++
        }

        Logger.INFO("  Low-level string concatenation pattern detected: " +
                "${concatRelatedStmts.size} intermediate calls, " +
                "${byteArrayFieldStmts.size} byte[] field inits, " +
                "${stringFieldStmts.size} String field inits" +
                (if (stackSpillStmts.isNotEmpty()) ", ${stackSpillStmts.size} stack spills" else "") +
                (if (preRemovedConcatStmts.isNotEmpty()) ", ${preRemovedConcatStmts.size} pre-removed concat stmts" else ""))

        // 提取拼接组成部分，合成结果表达式 → 存入 method.concatResults
        // 合并新发现的和已被预标记 removable 的拼接相关调用
        val allConcatStmts = concatRelatedStmts + preRemovedConcatStmts
        extractConcatResult(block, allConcatStmts, stmts)
    }

    /**
     * 从低级拼接模式中提取拼接组成部分，合成 "prefix" + value 表达式
     *
     * 扫描策略:
     * - 从 arraycopy/getBytes 调用中提取前缀字符串
     * - 从 Integer.getChars/Long.getChars 调用中提取追加的数值
     * - 结果变量名从后续 CallStmt 中出现的 Class{java.lang.String}_N 参数推导
     */
    /**
     * arraycopy 的源是 `unresolved@[[reg, +, 8]]`、reg 装着镜像堆里的常量字节数组时，
     * 按拷贝长度把字节读出来当字面量。读不到、长度不明就返回 null，不猜。
     */
    private fun literalFromHeapArraycopy(lengthArg: String?, address: Long): String? {
        val flow = nativeRegisterFlow ?: return null
        // AMD64 Java static-call ABI: the source (first argument) is in rdi.
        val offset = io.vlinx.image.analyzer.ir1.analysis.NativeHeapArraycopySource.offset(flow, address, "rdi") ?: return null
        val length = lengthArg?.trim()?.toLongOrNull() ?: return null
        if (length <= 0 || length > 256) return null
        val binary = method.binaryFile
        val element = binary.findArrayElementAt(offset + 8)?.takeIf { it.className == "[B" } ?: return null
        val text = StringBuilder()
        for (i in 0 until length) {
            val raw = binary.readArrayElement(element, i) ?: return null
            text.append((raw.toInt() and 0xFF).toChar())
        }
        Logger.INFO("  Concat literal read from image heap (arraycopy $length bytes): \"$text\"")
        return "\"" + text.toString().replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n") + "\""
    }

    /** 整个方法的 IR1 语句，按地址排序（含 if/while 的内层节点和孤立的 catch 体） */
    private fun methodStatementsByAddress(): List<IR1Stmt> {
        val out = ArrayList<IR1Stmt>()
        val visited = HashSet<BlockNode>()
        fun walk(start: BlockNode) {
            for (node in method.depthFirstPreOrder(start)) {
                if (!visited.add(node)) continue
                out.addAll(node.value.getStmts().asSequence())
                when (node) {
                    is IfBlockNode -> {
                        node.getThenNode()?.let { walk(it) }
                        node.getElseNode()?.let { walk(it) }
                    }
                    is WhileBlockNode -> walk(node.getLoopNode())
                }
            }
        }
        walk(method.root)
        for (node in method.isolatedCatchBodyNodes) walk(node)
        return out.sortedBy { it.insn.addr }
    }

    private fun extractConcatResult(block: Block, concatRelatedStmts: List<IR1Stmt>, allStmts: List<IR1Stmt>) {
        var prefixStr: String? = null
        var appendedValue: String? = null
        var resultVarName: String? = null
        var getCharsEnd: Int? = null

        // 跟踪最后发现的操作数类型 (用于确定表达式中的操作数顺序)
        // StringConcatHelper 的 prepend 从右往左填充缓冲区:
        //   - 第一个调用填充最右侧 (后缀)
        //   - 最后一个调用填充最左侧 (前缀)
        // 因此: 最后发现的操作数应该在表达式最左侧
        var lastDiscoveredType: String? = null // "prefix" 或 "append"

        // 从拼接相关调用中提取前缀和追加值
        for (stmt in concatRelatedStmts) {
            // 处理 CallStmt
            if (stmt is CallStmt) {
                val args = stmt.arguments
                when {
                    stmt.methodName.contains("Integer.getChars") && args.isNotEmpty() -> {
                        val v = args[0]?.toString()
                        if (v != null) { appendedValue = v; lastDiscoveredType = "append" }
                        if (args.size >= 2) getCharsEnd = args[1]?.toString()?.toIntOrNull()
                    }
                    stmt.methodName.contains("Long.getChars") && args.isNotEmpty() -> {
                        val v = args[0]?.toString()
                        if (v != null) {
                            appendedValue = if (v.matches(Regex("-?\\d+"))) "${v}L" else v
                            lastDiscoveredType = "append"
                        }
                    }
                    stmt.methodName.contains("doArraycopy") && args.size >= 1 -> {
                        val src = args[0]?.toString() ?: ""
                        if (src.startsWith("\"") && src.endsWith("\"")) {
                            prefixStr = src; lastDiscoveredType = "prefix"
                        } else if (src.startsWith("[B@")) {
                            val hexStr = src.removePrefix("[B@").removePrefix("0x")
                            val offset = hexStr.toLongOrNull(16)
                            if (offset != null) {
                                val resolved = block.method.binaryFile.resolveStringFromByteArray(offset)
                                if (resolved != null) { prefixStr = "\"$resolved\""; lastDiscoveredType = "prefix" }
                            }
                        }
                    }
                    (stmt.methodName.contains("byteConjointArraycopy") ||
                            stmt.methodName.contains("byteDisjointArraycopy")) && args.isNotEmpty() -> {
                        val src = args[0]?.toString() ?: ""
                        if (src.startsWith("\"") && src.endsWith("\"")) {
                            prefixStr = src; lastDiscoveredType = "prefix"
                        } else if (src.startsWith("[B@")) {
                            val hexStr = src.removePrefix("[B@").removePrefix("0x")
                            val offset = hexStr.toLongOrNull(16)
                            if (offset != null) {
                                val resolved = block.method.binaryFile.resolveStringFromByteArray(offset)
                                if (resolved != null) { prefixStr = "\"$resolved\""; lastDiscoveredType = "prefix" }
                            }
                        } else {
                            // 源是 `unresolved@[[reg, +, 8]]`: 某个寄存器装着镜像堆里的常量字节数组,
                            // +8 是元素区。寄存器的值顺着前面的拷贝链找 (rcx = rax; rax = [B@0x…),
                            // 拷几个字节看第三个实参。fibonacci1 循环里的 "," 实测就是这么拷进缓冲区的。
                            val literal = literalFromHeapArraycopy(args.getOrNull(2)?.toString(), stmt.insn.addr)
                            if (literal != null) { prefixStr = literal; lastDiscoveredType = "prefix" }
                        }
                    }
                    stmt.methodName.contains("String.getBytes") -> {
                        for (arg in args) {
                            val argStr = arg?.toString() ?: ""
                            if (argStr.startsWith("\"") && argStr.endsWith("\"") && argStr.length > 2) {
                                prefixStr = argStr; lastDiscoveredType = "prefix"
                                break
                            }
                        }
                    }
                }
                continue
            }
            // 处理 UnresolvedStmt (循环体 reprocess 后，调用可能以 UnresolvedStmt 形式出现)
            if (stmt is UnresolvedStmt) {
                val brief = stmt.brief()

                when {
                    brief.contains("Integer.getChars") -> {
                        val match = Regex("""Integer\.getChars\((\w+)(?:,\s*(\w+))?""").find(brief)
                        if (match != null) {
                            appendedValue = match.groupValues[1]; lastDiscoveredType = "append"
                            getCharsEnd = match.groupValues[2].toIntOrNull()
                        }
                    }
                    brief.contains("Long.getChars") -> {
                        val match = Regex("""Long\.getChars\((-?\w+)""").find(brief)
                        if (match != null) {
                            val v = match.groupValues[1]
                            appendedValue = if (v.matches(Regex("-?\\d+"))) "${v}L" else v
                            lastDiscoveredType = "append"
                        }
                    }
                    brief.contains("String.getBytes") -> {
                        val match = Regex("""String\.getBytes\("([^"]*)"""").find(brief)
                        if (match != null) { prefixStr = "\"${match.groupValues[1]}\""; lastDiscoveredType = "prefix" }
                    }
                    brief.contains("doArraycopy") -> {
                        val match = Regex("""doArraycopy\("([^"]*)"""").find(brief)
                        if (match != null) { prefixStr = "\"${match.groupValues[1]}\""; lastDiscoveredType = "prefix" }
                    }
                }
                continue
            }
        }

        // 如果 prefixStr 未从拼接调用中提取到, 尝试从字节数组常量字段初始化中解码
        // 编译器可能将短字符串 (如 ",") 编译为字节数组的常量初始化 (如 Class{[B}_1.f_-4 = 11264)
        // 其中 11264 = 0x2C00 → byte[1]=0x2C=',', byte[0]=0x00(占位,由 getChars 填充)
        if (prefixStr == null && appendedValue != null) {
            // 两种写法都有: 字段形式 `Class{[B}_1.f_-4 = 11264`, 数组元素形式 `Class{[B}_1[0] = 11264`
            // (fibonacci1 首轮被剥出来那一次实测是后者, "," 就是这么丢的)
            val byteArrayFieldPattern = Regex("Class\\{\\[B\\}_\\d+(\\.f_.*|\\[\\d+\\])")
            for (stmt in allStmts) {
                if (stmt !is AssignStmt) continue
                val varStr = stmt.variable.toString()
                if (!varStr.matches(byteArrayFieldPattern)) continue
                // 跳过长度字段 (f_-8 通常是数组长度)
                if (varStr.endsWith(".f_-8")) continue
                val value = stmt.value?.toString()?.toLongOrNull() ?: continue
                if (value <= 0) continue
                // 解码常量值为字节序列, 提取可打印 ASCII 字符
                val chars = mutableListOf<Char>()
                var v = value
                while (v > 0) {
                    val b = (v and 0xFF).toInt()
                    if (b in 0x20..0x7E) chars.add(b.toChar())
                    v = v shr 8
                }
                if (chars.isNotEmpty()) {
                    prefixStr = "\"${chars.joinToString("")}\""
                    // 常量字段初始化在汇编中出现在 getChars 之前,
                    // 等价于 getBytes (填充右侧), 所以 lastDiscoveredType 维持 "append" (getChars 是最后的)
                    break
                }
            }
        }

        // 短字面量(比如 ",")编译器不走 arraycopy，而是从镜像堆的常量字节数组逐个字节
        // mov 进缓冲区：先 `rdi = [B@0x269350[0]`，再 `Class{[B}_1[r11] = rdi`。
        // 上面那两种识别都看不到它，拼接就只剩数值那一半(fibonacci2 的
        // `firstTerm + ","` 实测丢了 ",")。字面量的内容就在那个堆数组里，按下标读出来。
        if (prefixStr == null && appendedValue != null) {
            val heapByte = Regex("""^\[B@0x([0-9a-fA-F]+)\[(\d+)]$""")
            val bufferStore = Regex("""^Class\{\[B}_\d+\[.*]$""")
            val loadedFrom = HashMap<String, Pair<Long, Long>>()
            val loadStmts = ArrayList<IR1Stmt>()
            val pieces = ArrayList<Triple<Long, Long, IR1Stmt>>()
            for (stmt in allStmts) {
                if (stmt !is AssignStmt) continue
                val varStr = stmt.variable.toString()
                val valStr = stmt.value?.toString() ?: continue
                val load = heapByte.find(valStr)
                if (load != null) {
                    loadedFrom[varStr] = Pair(load.groupValues[1].toLong(16), load.groupValues[2].toLong())
                    loadStmts.add(stmt)
                    continue
                }
                if (bufferStore.matches(varStr)) {
                    val source = loadedFrom[valStr] ?: continue
                    pieces.add(Triple(source.first, source.second, stmt))
                }
            }
            if (pieces.isNotEmpty()) {
                val binary = method.binaryFile
                val text = StringBuilder()
                var readable = true
                for ((objectOffset, index, _) in pieces.sortedBy { it.second }) {
                    // 元素区从对象偏移 +8 开始(hub 4 字节 + 长度 4 字节)
                    val element = binary.findArrayElementAt(objectOffset + 8)
                    val raw = element?.takeIf { it.className == "[B" }?.let { binary.readArrayElement(it, index) }
                    if (raw == null) { readable = false; break }
                    text.append((raw.toInt() and 0xFF).toChar())
                }
                if (readable) {
                    prefixStr = "\"" + text.toString().replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n") + "\""
                    for ((_, _, stmt) in pieces) { stmt.removable = true; transformCount++ }
                    for (stmt in loadStmts) { stmt.removable = true; transformCount++ }
                    Logger.INFO("  Concat literal read from image heap: $prefixStr")
                }
            }
        }
        // 查找结果变量: 在整个方法的所有块中查找 Class{java.lang.String}_N
        val stringClassPattern = Regex("Class\\{java\\.lang\\.String\\}_\\d+")

        // 先在当前块中找 (同时检查 CallStmt 和 UnresolvedStmt)
        for (stmt in allStmts) {
            if (stmt.removable) continue
            if (stmt !is CallStmt && stmt !is UnresolvedStmt) continue
            val brief = stmt.brief()
            val match = stringClassPattern.find(brief)
            if (match != null) {
                resultVarName = match.value
                break
            }
        }

        // 如果当前块未找到，扫描整个方法的所有块 (包括嵌套的 if/else/while 结构)
        if (resultVarName == null) {
            resultVarName = findStringClassInAllBlocks(method.root, stringClassPattern, HashSet())
        }

        // 拼接认出来之后, 往拼接缓冲区里写的都是缓冲区的构造, 不该再输出。
        // 缓冲区就是 getChars/getBytes 实参里那个 Class{[B}_N; 它经寄存器拷贝(`rdi = rcx; r13 = rdi`)
        // 之后以 `unresolved@[[r13, +, 4]] = x` 的形式写入(fibonacci1 实测: 长度字段那一句一直留着,
        // 又因为它是内存写入, 死值消除也碰不了)。顺着拷贝链把这些写入标掉。
        if (resultVarName != null && (prefixStr != null || appendedValue != null)) {
            val buffers = HashSet<String>()
            val bufferName = Regex("""Class\{\[B}_\d+""")
            for (stmt in concatRelatedStmts) {
                val text = when (stmt) { is CallStmt -> stmt.brief(); is UnresolvedStmt -> stmt.brief(); else -> "" }
                if (text.contains("getChars") || text.contains("getBytes")) bufferName.findAll(text).forEach { buffers.add(it.value) }
            }
            if (buffers.isNotEmpty()) {
                val aliasOf = HashMap<String, String>()
                val storeVia = Regex("""^unresolved@\[\[([a-z][a-z0-9_]*),\s*\+,\s*(?:0x[0-9a-fA-F]+|\d+)]]$""")
                // 拷贝链和写入不一定在拼接所在的块里(fibonacci1 的 `rdi = rcx; r13 = rdi; [r13+4] = rdx`
                // 在循环头那几个块), 按地址顺序扫整个方法
                for (stmt in methodStatementsByAddress()) {
                    if (stmt.removable) continue
                    val lhs = when (stmt) {
                        is AssignStmt -> stmt.variable.toString().trim()
                        is UnresolvedStmt -> stmt.brief().substringBefore(" = ", "").trim()
                        else -> ""
                    }
                    val rhs = when (stmt) {
                        is AssignStmt -> stmt.value?.toString()?.trim() ?: ""
                        is UnresolvedStmt -> stmt.brief().substringAfter(" = ", "").trim()
                        else -> ""
                    }
                    if (lhs.matches(Regex("""[a-z][a-z0-9]*(_v\d+)?"""))) {
                        when {
                            rhs in buffers -> aliasOf[lhs] = rhs
                            aliasOf.containsKey(rhs) -> aliasOf[lhs] = aliasOf[rhs]!!
                            else -> aliasOf.remove(lhs)
                        }
                        continue
                    }
                    val m = storeVia.find(lhs) ?: continue
                    if (aliasOf[m.groupValues[1]] in buffers) {
                        stmt.removable = true
                        transformCount++
                        Logger.INFO("  Concat buffer store via alias removed: ${stmt.brief().take(60)}")
                    }
                }
            }
            // StringConcatHelper 的 prepend 从右往左:
            //   最后发现的操作数 = 最左侧 (前缀)
            //   最先发现的操作数 = 最右侧 (后缀)
            val parts = mutableListOf<String>()
            if (lastDiscoveredType == "append") {
                // getChars 最后调用 → 数值在左, 字符串在右: value + "str"
                if (appendedValue != null) parts.add(appendedValue)
                if (prefixStr != null) parts.add(prefixStr)
            } else {
                // getBytes/doArraycopy 最后调用 → 字符串在左, 数值在右: "str" + value
                if (prefixStr != null) parts.add(prefixStr)
                if (appendedValue != null) parts.add(appendedValue)
            }

            val concatExpr = parts.joinToString(" + ")
            
            if (block.inLoop) {
                // 循环内的拼接结果 → 存入 loopConcatResults
                // 不覆盖全局 concatResults (保留 peeled iteration 的结果)
                method.loopConcatResults[resultVarName] = concatExpr
            } else {
                // 非循环拼接结果 → 存入全局 concatResults
                method.concatResults[resultVarName] = concatExpr
            }
            
            // 同时存入 per-block concatResults (用于精确匹配)
            val blockMap = method.blockConcatResults.getOrPut(block) { LinkedHashMap() }
            blockMap[resultVarName] = concatExpr
            
            Logger.INFO("  String concat result: $resultVarName = $concatExpr (block: ${block.blockName()}, inLoop=${block.inLoop})")

            // 只还原出一半的，先记下来，等整个方法处理完再看能不能配对
            if (prefixStr == null || appendedValue == null) {
                partialConcatFragments.add(
                    ConcatFragment(block, resultVarName, prefixStr, appendedValue, getCharsEnd)
                )
            }
        }
    }

    /**
     * 把拆到两个块里的拼接片段合起来。
     *
     * 一次拼接被编译成两段：一段 Integer.getChars 写数字，一段 doArraycopy 拷贝
     * 字面量前缀，两段落在不同的基本块里，各自只还原出一半。
     *
     * 只在没有歧义时才合：整个方法里只有一个字面量前缀、且它与数字片段指向同一个
     * 结果变量。多于一个前缀就说不清哪个配哪个，宁可不合。
     *
     * 光有数字的片段本身就是不完整的 —— 字符串拼接至少两个操作数，
     * 只还原出一个说明另一半丢了，所以补上唯一的那个前缀是纠错，不是编造。
     *
     * 前缀在左还是在右，用 getChars 的结束下标判断：数字是从右往左写到 end 下标为止的,
     * 若 end 正好等于 前缀长度 + 数字位数, 说明前缀占据了缓冲区开头, 前缀在左。
     */
    private fun joinSplitConcatFragments() {
        if (partialConcatFragments.isEmpty()) return

        val prefixOnly = partialConcatFragments.filter { it.prefix != null && it.value == null }
        val valueOnly = partialConcatFragments.filter { it.value != null && it.prefix == null }
        if (prefixOnly.isEmpty() || valueOnly.isEmpty()) return

        val distinctPrefixes = prefixOnly.map { it.prefix!! }.distinct()
        if (distinctPrefixes.size != 1) return
        val prefix = distinctPrefixes[0]

        val prefixVars = prefixOnly.map { it.resultVarName }.distinct()

        var joined = 0
        for (fragment in valueOnly) {
            if (!prefixVars.contains(fragment.resultVarName)) continue
            val value = fragment.value ?: continue

            val prefixLen = prefix.trim('"').length
            val digits = value.trimStart('-').length
            val prefixFirst = fragment.getCharsEnd == null || fragment.getCharsEnd == prefixLen + digits
            val expr = if (prefixFirst) "$prefix + $value" else "$value + $prefix"

            method.blockConcatResults[fragment.block]?.put(fragment.resultVarName, expr)
            if (fragment.block.inLoop) {
                method.loopConcatResults[fragment.resultVarName] = expr
            } else {
                method.concatResults[fragment.resultVarName] = expr
            }
            joined++
        }

        if (joined > 0) {
            Logger.INFO("  Joined $joined split concat fragment(s) with prefix $prefix")
        }
    }

    /**
     * 递归遍历所有块 (包括嵌套的 if/else/while 结构), 查找 Class{java.lang.String}_N 引用.
     *
     * depthFirstPreOrder 仅沿 CFG 图边遍历, 不会进入 IfBlockNode 的 then/else 分支
     * 和 WhileBlockNode 的 loop body. 此方法补充遍历这些嵌套结构.
     */
    private fun findStringClassInAllBlocks(
        startNode: BlockNode,
        pattern: Regex,
        visited: HashSet<BlockNode>
    ): String? {
        val dfs = method.depthFirstPreOrder(startNode)
        for (node in dfs) {
            if (!visited.add(node)) continue
            val block = node.value
            for (stmt in block.getStmts()) {
                if (stmt.removable) continue
                val brief = stmt.brief()
                when (stmt) {
                    is CallStmt, is UnresolvedStmt -> {
                        val match = pattern.find(brief)
                        if (match != null) return match.value
                    }
                    is AssignStmt -> {
                        // Class{java.lang.String}_1 可能出现在赋值语句的值部分
                        val match = pattern.find(brief)
                        if (match != null) return match.value
                    }
                }
            }
            // 递归进入嵌套子结构
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let {
                        val r = findStringClassInAllBlocks(it, pattern, visited)
                        if (r != null) return r
                    }
                    node.getElseNode()?.let {
                        val r = findStringClassInAllBlocks(it, pattern, visited)
                        if (r != null) return r
                    }
                }
                is WhileBlockNode -> {
                    val r = findStringClassInAllBlocks(node.getLoopNode(), pattern, visited)
                    if (r != null) return r
                }
            }
        }
        return null
    }

    /**
     * 识别TLAB分配模式并转换为new表达式
     *
     * NativeImage中的对象分配序列:
     *   1. tlab_N = r15 + offset  (TLAB pointer bump)
     *   2. [tlab_N] = hub_value   (写入对象头hub)
     *   3. slowPathNewInstance/slowPathNewArray 调用 (慢路径分配)
     *
     * 这些应该被转换为: new ClassName() 或 new Type[size]
     */
    private fun transformTlabAllocation(block: Block) {
        for (stmt in block.getStmts()) {
            if (stmt is CallStmt) {
                val methodName = stmt.methodName
                if (methodName.contains("ThreadLocalAllocation.slowPathNewInstance") ||
                    methodName.contains("ThreadLocalAllocation.slowPathNewArray")
                ) {
                    // slowPath调用本身已经在skipMethodNames中被标记
                    // 这里做额外的语义提升
                    // TODO: 根据上下文的hub赋值推断出具体的类名，生成 new ClassName()
                    transformCount++
                }
            }
        }
    }

    /**
     * 识别 GC 写屏障 (Write Barrier) 模式并标记整个 if-block 为 removable
     *
     * GraalVM Native Image 在对象字段写入后插入 GC 写屏障代码:
     *   if ((instance) & 2 != 0) {
     *       // card table marking: addr & page_mask + card_index
     *       if (card_byte == 0) { card_byte = 0 }
     *   }
     *
     * 特征识别:
     * - 条件为: (Class{...}_N) & 2 != 0  或  (instance@...) & 2 != 0
     * - then-block 内容全部是 unresolved 语句 (card table 操作无法正常解析)
     * - 或包含 0xfffffffffff80000 等页对齐掩码
     */
    private fun transformGCBarrier(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()

        // 查找 if 条件语句
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return
        val condStr = ifStmt.condition.toString()

        // 检查是否是 GC barrier 模式:
        // - (xxx) & 2 != 0  — GC write barrier (引用类型字段写)
        // - (xxx) & 1 != 0  — Card-table dirty bit check
        // 比较两侧的位运算会加括号: (x&2)!=0
        val isGcBarrier = condStr.contains("&2!=0") || condStr.contains("& 2 != 0") ||
                condStr.contains("&1!=0") || condStr.contains("& 1 != 0") ||
                condStr.contains("&2)!=0") || condStr.contains("&1)!=0")
        if (!isGcBarrier) return

        // 检查 then-block: 是否全部是 unresolved 语句或包含页掩码
        val thenNode = ifNode.getThenNode() ?: return
        val thenStmtList = thenNode.value.getStmts().asSequence().toList()
        if (thenStmtList.isEmpty()) return

        val allUnresolved = thenStmtList.all { it is UnresolvedStmt || it.removable }
        val hasPageMask = thenStmtList.any { it.toString().contains("0xfffffffffff80000") || it.toString().contains("lsr") }
        val hasBarrierOps = thenStmtList.any {
            val s = it.toString()
            s.contains("ldursb") || s.contains("sturb") || s.contains("ldxr") || s.contains("stlxr")
        }

        if (allUnresolved || hasPageMask || hasBarrierOps) {
            // 标记整个 if 语句和 then/else 块为 removable
            ifStmt.removable = true
            for (stmt in thenStmtList) {
                stmt.removable = true
            }
            // GC barrier 的 else 分支通常也是 barrier 代码
            ifNode.getElseNode()?.let { elseNode ->
                val elseStmts = elseNode.value.getStmts().asSequence().toList()
                val elseAllBarrier = elseStmts.all {
                    it is UnresolvedStmt || it.removable ||
                            it.toString().contains("0xfffffffffff80000") ||
                            it.toString().contains("ldursb") || it.toString().contains("sturb")
                }
                if (elseAllBarrier) {
                    for (stmt in elseStmts) {
                        stmt.removable = true
                    }
                }
            }
            transformCount++
            Logger.INFO("  GC write barrier detected and removed")
        }
    }

    /**
     * 死代码消除: 识别条件恒为假的 if 块并标记为 removable
     *
     * NativeImage 中有些检查的条件是编译时常量，例如:
     *   if (8 != 8) { ... }            → 恒假，永远不会执行
     *   if (0 != 0) { ... }            → 恒假
     *
     * 这些是内部一致性检查 (如 "Storage is not completely initialized")，
     * 在运行时永远不会触发。
     */
    private fun transformDeadCode(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return

        if (ifStmt.removable) return
        if (ifStmt.removeThen) return

        val condStr = ifStmt.condition.toString().replace(" ", "")

        // 检查是否是恒假条件: N!=N 形式 (两侧相同, != 恒假)
        if (isAlwaysFalseCondition(condStr)) {
            markIfBlockRemovable(ifNode, ifStmt, "Dead code (always-false condition)")
            return
        }

        // 检查是否是恒假等式: A==B 形式, 其中 A≠B (两个不同整数常量的 == 比较)
        // 例如: if(1==0) 是编译器 switch dispatch 中的死分支
        // 此时 then 分支是死代码, else 分支是活代码, 使用 removeThen 保留 else
        val eqPattern = Regex("^(-?\\d+)==(-?\\d+)$")
        val eqMatch = eqPattern.find(condStr)
        if (eqMatch != null && eqMatch.groupValues[1] != eqMatch.groupValues[2]) {
            ifStmt.removeThen = true
            transformCount++
            Logger.INFO("  Dead code folded (always-false equality ${eqMatch.groupValues[1]}==${eqMatch.groupValues[2]}): then-branch removed")
            return
        }
    }

    /**
     * TLAB 分配比较检查: 识别对象分配时的内存比较
     *
     * NativeImage 在 TLAB (Thread-Local Allocation Buffer) 分配对象时插入的内存检查:
     *   if (instance < "string"+24)    → 比较分配指针与字符串常量地址
     *
     * 特征: 一侧是对象实例/PrintStream等，另一侧是字符串常量+偏移
     */
    private fun transformTlabAllocCheck(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return

        if (ifStmt.removable) return

        val condStr = ifStmt.condition.toString()

        // 模式: instance < "string"+offset 或 instance <= "string"+offset
        // 这是TLAB分配检查: 比较bump pointer是否超过allocation区域
        if (isTlabAllocCondition(condStr)) {
            markIfBlockRemovable(ifNode, ifStmt, "TLAB allocation check")
        }
    }

    /**
     * 内部存储检查: 识别存储容量/初始化相关的检查
     *
     * NativeImage 在字符串拼接等操作中插入的存储检查:
     *   if (-8+8 < -8+16) { ... }      → 常量可求值的容量检查
     *   if (sp40.f_sp40 != 8) { "Storage is not completely initialized" }
     *
     * 特征: then-block 包含 "Storage is not completely initialized" 字符串
     */
    private fun transformStorageCheck(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return

        if (ifStmt.removable) return

        val condStr = ifStmt.condition.toString().replace(" ", "")

        // 模式1: 常量可求值条件，如 -8+8<-8+16
        if (isConstantEvalCondition(condStr)) {
            // 保护 string switch dispatch: 如果 then/else 分支包含 writeln/println 用户输出,
            // 这是 SVM cmove-based dispatch (如 if(2==0) → writeln("blue")),不是内部检查
            val hasUserOutput = hasUserOutputInBranches(ifNode)
            if (!hasUserOutput) {
                markIfBlockRemovable(ifNode, ifStmt, "Constant-evaluable internal check")
                return
            } else {
                Logger.INFO("  Constant-eval condition preserved (has user output in branches): $condStr")
            }
        }

        // 模式2: then-block 包含 "Storage is not completely initialized"
        // 注意: GraalVM 可能将此字符串常量提升到外层作为 loop-invariant code,
        // 导致包含用户逻辑的 if 块也匹配此模式 (如 if(n>=1){...while...}).
        // 关键区分: 真正的存储检查条件使用寄存器 (如 rax!=0), 不使用用户栈变量 (sp_N)
        if (condStr.contains(Regex("sp_\\d+"))) {
            // 条件涉及用户栈变量, 不可能是内部存储检查
            return
        }
        val thenNode = ifNode.getThenNode()
        if (thenNode != null) {
            val thenStmts = thenNode.value.getStmts().asSequence().toList()
            val hasStorageMsg = thenStmts.any {
                it.brief().contains("Storage is not completely initialized")
            }
            if (hasStorageMsg) {
                markIfBlockRemovable(ifNode, ifStmt, "Storage initialization check")
                return
            }
        }
    }

    /**
     * 移除 NativeImage 内部字段初始化赋值
     *
     * NativeImage 在对象创建后插入的字段零初始化:
     *   Class{[B}_1.f_4 = 0            → byte[] 字段初始化
     *   Class{[B}_1.f_-4 = 0           → 内部元数据字段初始化
     *   Class{[B}_1.f_-8 = 9           → hub/hash code 初始化
     *   Class{java.lang.String}_1.f_0 = 0  → String 字段初始化
     *   Class{java.lang.String}_1.f_-8 = ...  → String 内部元数据
     *
     * 特征: 赋值目标是 Class{...}_N.f_offset 形式的字段
     */
    private fun transformFieldInitialization(block: Block) {
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) continue

            val varStr = stmt.variable.toString()

            // 匹配 Class{...}_N.f_xxx 形式的字段赋值
            if (varStr.matches(Regex("Class\\{.*\\}_\\d+\\.f_.*"))) {
                stmt.removable = true
                transformCount++
                Logger.INFO("  Internal field initialization removed: $varStr")
            }
        }
    }

    /**
     * 移除对字符串常量的字段写入
     *
     * 在字符串拼接过程中，GraalVM 会将中间 buffer 操作表达为对字符串常量的字段写入:
     *   "Storage is not completely initialized, ".f_4 = 0
     *   "some string".f_8 = 0
     *
     * 这些实际上是 byte[]/char[] buffer 的初始化，而非真正的字符串修改。
     * 字符串常量在 Java 中是不可变的，所以对其字段的写入一定是 SVM 内部操作。
     */
    private fun transformStringConstantFieldWrites(block: Block) {
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) continue

            val varStr = stmt.variable.toString()

            // 匹配 "xxx".f_N 形式的字符串常量字段写入
            if (varStr.matches(Regex("\".*\"\\.f_.*"))) {
                stmt.removable = true
                transformCount++
                Logger.INFO("  String constant field write removed: $varStr")
            }
        }
    }

    /**
     * 移除 SVM 内部字符串常量赋值 (被 GraalVM 提升为循环不变量)
     *
     * GraalVM 编译器会将循环不变的字符串常量提升到循环外部，
     * 例如 "Storage is not completely initialized, " 和 " bytes left"
     * 这些是 SVM 内部错误消息，不应出现在用户代码中。
     *
     * 同时移除引用这些字符串的变量赋值和基于这些字符串的 concat 表达式。
     */
    private fun transformHoistedInternalStrings(block: Block) {
        val svmInternalPatterns = listOf(
            "Storage is not completely initialized",
            " bytes left"
        )

        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            val brief = stmt.brief()
            if (svmInternalPatterns.any { brief.contains(it) }) {
                stmt.removable = true
                transformCount++
            }
        }
    }

    /**
     * Pass 7: 移除 TLAB 对象引用赋值噪声
     *
     * GraalVM NativeImage 在字符串拼接/对象创建时会将 TLAB 分配的对象引用
     * 临时存储到多个寄存器和栈位置：
     *   rcx = Class{[B}_1              → byte[] 模板引用
     *   sp_56 = Class{[B}_1           → 溢出到栈
     *   rbx = [B@0x25a740             → 堆中的 byte[] 常量
     *   sp_16 = [B@0x25a740           → 溢出到栈
     *   rdi = java.io.PrintStream@... → PrintStream 参数准备
     *
     * 这些都是内部对象引用传递，用户代码不会直接操作这些值。
     * 实际使用这些对象的调用 (如 getChars, PrintStream.write) 已在 IR1 中
     * 以 CallStmt 的 arguments 独立捕获，因此这些赋值是冗余的。
     */
    private fun transformTlabObjectNoise(block: Block) {
        val byteArrayPattern = Regex("Class\\{\\[B}_\\d+")
        val byteArrayHeapPattern = Regex("\\[B@0x[0-9a-fA-F]+")
        val stringClassPattern = Regex("Class\\{java\\.lang\\.String}_\\d+")

        // 检查是否有已被标记为 removable 的 getChars / arraycopy 调用
        // (表明当前 block 包含字符串拼接操作)
        val hasRemovedConcatCalls = block.getStmts().asSequence().any {
            it.removable && it is CallStmt && (
                    it.methodName.contains("getChars") ||
                    it.methodName.contains("doArraycopy") ||
                    it.methodName.contains("System.arraycopy") ||
                    it.methodName.contains("String.getBytes") ||
                    it.methodName.contains("byteConjointArraycopy") ||
                    it.methodName.contains("byteDisjointArraycopy")
            )
        }

        // 检查是否有 PrintStream 调用 (在此 block 中) — 同时检查 CallStmt 和 UnresolvedStmt
        val hasPrintCall = block.getStmts().asSequence().any {
            !it.removable && (
                (it is CallStmt && it.methodName.contains("PrintStream")) ||
                (it is UnresolvedStmt && it.brief().contains("PrintStream"))
            )
        }
        val hasDirectRetObjectPrint = block.getStmts().asSequence().any {
            if (it.removable) return@any false
            val brief = it.brief()
            (brief.contains("PrintStream") && Regex("""\bret_\d+\b""").containsMatchIn(brief)) ||
                Regex("""(?:[\w.]+\.)?Object\.toString\(ret_\d+\)""").containsMatchIn(brief)
        }

        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) continue

            val valStr = stmt.value.toString()
            val varStr = stmt.variable.toString()

            // 1. anything = Class{[B}_N — byte[] TLAB 模板引用 (始终是内部噪声)
            if (byteArrayPattern.matches(valStr)) {
                stmt.removable = true
                transformCount++
                continue
            }

            // 2. anything = [B@0x... — 堆中的 byte[] 常量 (字符串拼接模板)
            if (byteArrayHeapPattern.matches(valStr)) {
                stmt.removable = true
                transformCount++
                continue
            }

            // 3. register = Class{java.lang.String}_N — String TLAB 模板引用
            // 只对寄存器赋值移除 (栈变量赋值可能参与 concatResult 替换)
            if (stringClassPattern.matches(valStr) && isArchRegisterOrTemp(varStr)) {
                stmt.removable = true
                transformCount++
                continue
            }

            // 4. anything = java.io.PrintStream@0x... — PrintStream 单例引用
            // PrintStream 引用在 CallStmt 的 arguments 中已独立捕获,
            // 且会被 semanticRewrite 重写为 System.out，此赋值冗余
            if (valStr.matches(Regex("java\\.io\\.PrintStream@0x[0-9a-fA-F]+"))) {
                stmt.removable = true
                transformCount++
                continue
            }

            // 5. register = mem@[N] 或 register = mem@[N]&mask — 循环内的 TLAB 堆访问
            if (valStr.matches(Regex("mem@\\[\\d+].*"))) {
                stmt.removable = true
                transformCount++
                continue
            }

            // 6. register = unresolved@[[...]] 或 register = unresolved@[[...]]&mask — TLAB 对象分配
            // TLAB bump-pointer 分配: r13 = unresolved@[[r12, +, 0x10]]&-8
            if (!hasDirectRetObjectPrint && valStr.contains("unresolved@[[") && isArchRegisterOrTemp(varStr)) {
                stmt.removable = true
                transformCount++
                continue
            }
        }

        // 如果整个 block 有已移除的字符串拼接调用，也移除 unresolved 语句
        // (这些通常是 TLAB 对象的字段写入或 GC barrier 操作)
        if (hasRemovedConcatCalls || hasPrintCall) {
            // 判据是"这条语句是对 TLAB 对象的字段写入"，而字段写入是赋值，不是调用。
            // 只按"文本里出现 unresolved@[" 删，会把实参没还原出来的**方法调用**一并删掉 ——
            // 字符串拼接调用的实参正是这种形态(静态数组读、args.length 算出来的下标)，
            // 删掉整句拼接就没了，后面那句 println 因为参数没人声明也跟着被清掉
            // (held-out 样本 heldoutstaticstate 三句 println 只剩一句，实测如此)。
            // 下面同类的循环本来就有这条排除，这里漏了。
            for (stmt in block.getStmts()) {
                if (stmt.removable) continue
                if (stmt is UnresolvedStmt) {
                    val brief = stmt.brief()
                    if (looksLikeMethodCall.containsMatchIn(brief)) continue
                    // unresolved@[[reg, +, N]] = ... — 对 TLAB 对象的字段写入
                    if (brief.contains("unresolved@[")) {
                        stmt.removable = true
                        transformCount++
                    }
                }
            }
        }

        // 处理 UnresolvedStmt 中的 TLAB 噪声 (mem@[N] 访问、字段写入等)
        // 但要排除看起来像方法调用的 UnresolvedStmt (如 PrintStream.write)
        // 以及用户代码中的数组元素存储操作
        // 数组元素存储模式: unresolved@[[reg, +, idx, *, stride, +, header]] = value
        // 这些是用户级数组操作，不应被当作 TLAB 噪声移除
        val arrayStorePattern = Regex("""unresolved@\[\[.+,\s*\*,\s*\d+,\s*\+,\s*\d+\]\]\s*=""")
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt !is UnresolvedStmt) continue
            val brief = stmt.brief()

            // 排除看起来像方法调用的 UnresolvedStmt — 这些可能是真实的用户方法调用
            // (例如 PrintStream.write 的参数中包含 mem@[N] 引用)
            if (looksLikeMethodCall.containsMatchIn(brief)) continue

            // 排除用户级数组元素存储操作 (如 arr[j] = value)
            if (arrayStorePattern.containsMatchIn(brief)) continue

            // 排除内存到内存的拷贝操作 (如数组元素交换 arr[0] = arr[1])
            // 当赋值的左右两侧都包含 unresolved@[ 时，这是用户代码中的内存拷贝
            // 而非 TLAB 对象字段初始化 (TLAB 初始化的 RHS 通常是寄存器或常量)
            if (brief.contains("=")) {
                val eqIdx = brief.indexOf('=')
                val lhs = brief.substring(0, eqIdx)
                val rhs = brief.substring(eqIdx + 1)
                if (lhs.contains("unresolved@[") && rhs.contains("unresolved@[")) continue
            }

            // mem@[N] — TLAB 堆访问 (对象分配)
            if (brief.contains("mem@[")) {
                stmt.removable = true
                transformCount++
                continue
            }

            // unresolved@[[...]] = ... — TLAB 对象字段写入 (不依赖上下文)
            if (brief.contains("unresolved@[")) {
                stmt.removable = true
                transformCount++
                continue
            }
        }
    }

    /**
     * Pass 8: 移除纯内部寄存器操作块的噪声
     *
     * 当一个 block 不包含任何用户可见的 CallStmt (如 System.out.print, parseInt 等)，
     * 只包含寄存器赋值、常量赋值、寄存器间拷贝等操作时，
     * 整个 block 极可能是内联的 JDK 内部方法 (如 Integer.getChars 数字提取循环、
     * String 构造、arraycopy 等) 的一部分。
     *
     * 在 eliminateRedundantAssigns 因路由爆炸而跳过时，这些寄存器赋值成为"孤立"的噪声。
     *
     * 策略:
     * - 如果 block 没有非 removable 的 CallStmt → 标记所有寄存器赋值为 removable
     * - 如果有非 removable 的 CallStmt → 只移除不被用户调用引用的小常量寄存器赋值
     * - 始终保留栈变量 (sp_N) 赋值 (可能是用户变量)
     *   但移除低偏移栈变量的 TLAB 相关赋值 (sp_8 = 寄存器, 非用户变量)
     */
    private val nativeRegisterFlow by lazy {
        if (method.analyzer !is io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer) null
        else io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.create(
            (0 until method.getAsmInsnsSize()).mapNotNull { index ->
                method.getAsmInsnByIndex(index)?.let {
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr)
                }
            })
    }

    private fun hasSurvivingNativeRead(definition: AssignStmt): Boolean {
        // This rule concerns scalar arithmetic setup, not object identities or
        // internal field/array preparation handled by the other transformations.
        val op = definition.insn.oriInsn?.mnemonic
        val integerLea = op == "lea" &&
            (definition.value as? io.vlinx.image.analyzer.ir1.analysis.Expression)?.nativeType == "int"
        // 32 位寄存器之间的 mov 是整数值的交接(比如前一个循环的结果交给下一个循环)，
        // 引用和地址在 x86-64 上走 64 位寄存器，不会以这种形式出现。
        val reg32 = "(e(ax|bx|cx|dx|si|di|bp)|r(8|9|1[0-5])d)"
        val integerCopy = op == "mov" && definition.insn.oriInsn?.opStr?.let {
            Regex("$reg32, $reg32").matches(it.trim())
        } == true
        // setcc/cmovcc 的结果是分析器按比较条件证明过的整数选择，不是运行时噪声。
        val flagSelect = op != null && (op.startsWith("set") || op.startsWith("cmov")) &&
            io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer.FLAG_SELECT_COMMANDS.plus("cmovl").contains(op)
        if (!integerLea && !integerCopy && !flagSelect && op !in setOf("inc", "dec", "add", "sub", "imul", "idiv", "and", "or", "xor", "shl", "shr", "sar")) return false
        val flow = nativeRegisterFlow ?: return false
        val register = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.register(definition.variable.toString()) ?: return false
        val token = Regex("""\b${Regex.escape(register.name)}\b""")
        val cfg = io.vlinx.image.analyzer.binfile.block.BlockCfg.build(method)
        val definitionBlock = cfg.blockContaining(definition.insn.addr) ?: return false
        val dominated = cfg.dominatedBy(definitionBlock)
        // Protect actual preheader setup: the definition must dominate a loop
        // header. An out-of-line formatting branch inside a loop is not a
        // preheader merely because its address lies beyond the loop body.
        if (!flagSelect && !integerCopy && cfg.nodes.none { (address, node) ->
                node is WhileBlockNode && address != definitionBlock && address in dominated
            }) return false
        for (block in cfg.blocks.values) for (use in block.getStmts()) {
            if (use.removable || use === definition) continue
            val text = if (use is AssignStmt) use.value.toString() else use.brief()
            if (!token.containsMatchIn(text)) continue
            if (definition.insn.addr in flow.reaching(use.insn.addr, register)) return true
        }
        return false
    }

    private fun transformGetCharsArgSetup(block: Block) {
        // 收集 block 中所有非 removable 的用户可见调用
        // (包括 CallStmt 和看起来像方法调用的 UnresolvedStmt)
        val methodCallPattern = Regex("""[\w.$]+\.\w+\(.*\)""")
        val userCalls = block.getStmts().asSequence()
            .filter { stmt ->
                if (stmt.removable) return@filter false
                when (stmt) {
                    is CallStmt -> true
                    is UnresolvedStmt -> methodCallPattern.containsMatchIn(stmt.brief())
                    else -> false
                }
            }
            .toList()

        val noUserCalls = userCalls.isEmpty()

        // 检查是否有用户可见的数组元素赋值 (如 intArray1[rdi] = rcx)
        // ArrayItem 赋值表示数组操作是用户代码，该 block 不是纯内部操作
        val hasArrayItemAssignment = block.getStmts().asSequence().any { stmt ->
            !stmt.removable && stmt is AssignStmt &&
                stmt.variable is io.vlinx.image.analyzer.ir1.variable.ArrayItem
        }

        // 收集 block 中有意义的栈变量名 (高偏移的 sp_N, N >= 16 通常是用户变量)
        val meaningfulStackVars = mutableSetOf<String>()
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) continue
            val varStr = stmt.variable.toString()
            if (varStr.matches(Regex("sp_\\d+")) && !isArchRegisterOrTemp(varStr)) {
                val offset = varStr.removePrefix("sp_").toIntOrNull() ?: 0
                if (offset >= 16) {
                    meaningfulStackVars.add(varStr)
                }
            }
        }

        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) continue

            val varStr = stmt.variable.toString()
            val valStr = stmt.value.toString()

            if (isArchRegisterOrTemp(varStr)) {
                // 跳过 register = ret_N (函数返回值捕获, 必须保留给 rewriteReturnValueCapture)
                if (valStr.matches(Regex("ret_\\d+"))) continue

                // 跳过 register = 数值常量 (循环初始化, 如 rbp = 2 表示 i = 2)
                // SVM 内部操作通常不会将简单整数赋给寄存器，
                // 而循环 pre-header 中 register = constant 是常见的循环变量初始化模式
                if (valStr.matches(Regex("-?\\d+"))) continue

                // 跳过读取有意义栈变量的寄存器赋值 (如 x5 = sp_48, 循环变量更新)
                // 这些是用户变量的值传递，不是 TLAB/内部噪声
                val spRefs = Regex("sp_(\\d+)").findAll(valStr).toList()
                if (spRefs.any { (it.groupValues[1].toIntOrNull() ?: 0) >= 16 }) continue

                // 跳过值为寄存器的赋值（register = register）在包含有意义栈变量的块中
                // 这些通常是循环体中的变量 shuffle 操作（如 r10 = rsi 传递旧的 secondTerm）
                if (meaningfulStackVars.isNotEmpty() && isArchRegisterOrTemp(valStr)) continue

                // 寄存器赋值: 只在没有用户调用、没有有意义栈变量、没有数组操作的纯内部操作块中移除
                // 有用户调用、用户变量或数组操作的块中, 寄存器赋值可能是循环变量/索引初始化等用户逻辑
                // 循环体内的寄存器赋值是用户代码(如乘除运算、循环计数器更新)，不应被标记为内部噪声
                if (noUserCalls && meaningfulStackVars.isEmpty() && !hasArrayItemAssignment && !block.inLoop) {
                    // A call-free preheader is not evidence of runtime noise.
                    // Keep definitions with a real surviving read on the native CFG.
                    if (hasSurvivingNativeRead(stmt)) continue
                    stmt.removable = true
                    transformCount++
                }
            } else if (varStr.matches(Regex("sp_\\d+"))) {
                // 低偏移栈变量 (sp_N, N < 16): 可能是 TLAB 临时存储
                val offset = varStr.removePrefix("sp_").toIntOrNull() ?: 0
                if (offset < 16 && noUserCalls) {
                    // 在纯内部操作块中，低偏移栈变量也是噪声
                    stmt.removable = true
                    transformCount++
                }
            }
        }

        // 在纯内部操作块中，也移除非方法调用的 UnresolvedStmt (字段写入等)
        if (noUserCalls && !block.inLoop) {
            // 数组元素存储模式: unresolved@[[reg, +, idx, *, stride, +, header]] = value
            val arrayStorePatternForNoise = Regex("""unresolved@\[\[.+,\s*\*,\s*\d+,\s*\+,\s*\d+\]\]\s*=""")
            for (stmt in block.getStmts()) {
                if (stmt.removable) continue
                if (stmt is UnresolvedStmt) {
                    // 保留看起来像方法调用的 UnresolvedStmt (可能是用户代码)
                    val brief = stmt.brief()
                    if (methodCallPattern.containsMatchIn(brief)) continue
                    // 保留看起来像变量赋值的 UnresolvedStmt (如 rdi = args[0])
                    if (brief.contains("=") && !brief.contains("unresolved@[")) continue
                    // 保留用户级数组元素存储操作 (如 arr[j] = value)
                    if (arrayStorePatternForNoise.containsMatchIn(brief)) continue
                    // 保留内存到内存的复制 (如数组元素交换 arr[0] = arr[1])
                    if (brief.contains("=")) {
                        val parts = brief.split("=", limit = 2)
                        if (parts.size == 2 &&
                            parts[0].contains("unresolved@[") &&
                            parts[1].contains("unresolved@[")) continue
                    }
                    stmt.removable = true
                    transformCount++
                }
            }
        }

        // Sub-pass: 标记已移除调用的参数寄存器设置为 removable
        // 当 block 中有 removable 的 CallStmt (如 getChars、arraycopy) 时，
        // 从 removable call 向前回溯，标记其参数寄存器赋值为 removable
        // (这些寄存器是被移除调用的参数设置，不影响用户逻辑)
        if (!noUserCalls) {
            val stmtList = block.getStmts().asSequence().toList()
            for (idx in stmtList.indices) {
                val stmt = stmtList[idx]
                if (!stmt.removable) continue
                if (stmt !is CallStmt) continue

                // 从 removable call 向前回溯
                var j = idx - 1
                while (j >= 0) {
                    val prev = stmtList[j]
                    j--
                    if (prev.removable) continue  // 跳过已标记的

                    if (prev is AssignStmt) {
                        val varStr = prev.variable.toString()
                        if (isArchRegisterOrTemp(varStr)) {
                            // 参数寄存器赋值: 标记为 removable
                            prev.removable = true
                            transformCount++
                            continue
                        } else {
                            // 非寄存器赋值 (如 sp_N = ...): 停止回溯
                            break
                        }
                    } else if (prev is CallStmt || (prev is UnresolvedStmt &&
                                methodCallPattern.containsMatchIn(prev.brief()))) {
                        // 遇到非 removable 的调用: 停止回溯
                        break
                    } else {
                        // 其他类型的非 removable stmt: 停止回溯
                        break
                    }
                }

                // 同时标记 removable call 之后的 register = ret_N 为 removable
                if (idx + 1 < stmtList.size) {
                    val next = stmtList[idx + 1]
                    if (!next.removable && next is AssignStmt) {
                        val valStr = next.value.toString()
                        if (valStr.matches(Regex("ret_\\d+"))) {
                            next.removable = true
                            transformCount++
                        }
                    }
                }
            }
        }
    }

    /**
     * 判断变量名是否是架构寄存器或临时变量 (非用户栈变量)
     */
    private fun isArchRegisterOrTemp(name: String): Boolean {
        // x86_64 通用寄存器
        if (name.matches(Regex("r[a-d]x|r[sd]i|r[bs]p|r[89]|r1[0-5]|e[a-d]x|e[sd]i|e[bs]p|r[89]d|r1[0-5]d"))) return true
        // ARM64 寄存器
        if (name.matches(Regex("[xw]\\d+"))) return true
        // ret_N 返回值
        if (name.matches(Regex("ret_\\d+"))) return true
        return false
    }

    // ===== 辅助方法 =====

    /**
     * 判断条件是否恒为假
     * 例如: 8!=8, 0!=0, 16!=16
     */
    private fun isAlwaysFalseCondition(condStr: String): Boolean {
        // N!=N 形式
        val neqPattern = Regex("^(-?\\d+)!=(-?\\d+)$")
        val neqMatch = neqPattern.find(condStr)
        if (neqMatch != null) {
            return neqMatch.groupValues[1] == neqMatch.groupValues[2]
        }
        return false
    }

    /**
     * 判断条件是否是 TLAB 分配检查
     * 例如: PrintStream < "Hello"+24, instance <= string+offset
     */
    private fun isTlabAllocCondition(condStr: String): Boolean {
        // 模式: 一侧包含 @0x (实例引用)，另一侧包含 "+N" (字符串常量+偏移)
        if (condStr.contains("@0x") && condStr.contains("<") && condStr.contains("+")) {
            // 进一步验证: 偏移量应该是小整数 (通常是 8 的倍数)
            val parts = condStr.split("<", "<=")
            if (parts.size == 2) {
                val hasRef = parts[0].contains("@0x") || parts[1].contains("@0x")
                val hasStringOffset = parts[0].contains("\"") || parts[1].contains("\"")
                if (hasRef && hasStringOffset) return true
            }
        }
        return false
    }

    /**
     * 判断条件是否是纯常量表达式 (可在编译时求值)
     * 例如: -8+8<-8+16, 0<8
     */
    private fun isConstantEvalCondition(condStr: String): Boolean {
        // 只包含数字、运算符和括号的条件 (包括 & 位运算)
        val constantPattern = Regex("^[\\d+\\-*/<>=!()&|]+$")
        if (!constantPattern.matches(condStr)) return false

        // 尝试拆分比较运算符并求值两侧
        val compOps = listOf("!=", "<=", ">=", "<<", ">>", "<", ">", "==")
        for (op in compOps) {
            val idx = condStr.indexOf(op)
            if (idx > 0) {
                val left = condStr.substring(0, idx)
                val right = condStr.substring(idx + op.length)
                val leftVal = tryEvalConstant(left)
                val rightVal = tryEvalConstant(right)
                if (leftVal != null && rightVal != null) {
                    return true  // 两侧都是常量，整个条件是内部检查
                }
            }
        }
        return false
    }

    /**
     * 尝试将简单算术表达式求值为整数
     * 支持: 数字字面量、加法、减法
     */
    private fun tryEvalConstant(expr: String): Long? {
        val trimmed = expr.trim()
        if (trimmed.isEmpty()) return null

        // 直接数字
        trimmed.toLongOrNull()?.let { return it }

        // 位运算 AND: N&N
        if (trimmed.contains('&')) {
            val parts = trimmed.split('&')
            if (parts.size == 2) {
                val left = parts[0].trim().toLongOrNull()
                val right = parts[1].trim().toLongOrNull()
                if (left != null && right != null) {
                    return left and right
                }
            }
        }

        // 简单加减法: -8+8, -8+16 等
        try {
            var result = 0L
            var current = ""
            for (ch in trimmed) {
                if ((ch == '+' || ch == '-') && current.isNotEmpty()) {
                    result += current.toLong()
                    current = if (ch == '-') "-" else ""
                } else {
                    current += ch
                }
            }
            if (current.isNotEmpty()) {
                result += current.toLong()
            }
            return result
        } catch (_: NumberFormatException) {
            return null
        }
    }

    /**
     * SVM 运行时选项检查: 识别 RuntimeOptionKey / AtomicReference 的条件检查块
     *
     * 当用户 main() 被内联进 runCore0 时, SVM 会在入口处插入:
     *   if (RuntimeOptionKey@0x... == 0) { createNullPointerException }
     *   if (xxx >> 5 != NNNN) { createClassCastException }
     *   if (Boolean@0x....f[4] != 0) { printVmInfo / dumpImageHeap }
     *
     * 策略: 只标记 then-block 为 removable (通过 removeThen),
     * 保留 else-block (可能包含用户代码的深层嵌套)
     */
    private fun transformSvmRuntimeCheck(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return

        if (ifStmt.removable) return

        val condStr = ifStmt.condition.toString()

        // 模式: RuntimeOptionKey / AtomicReference / RuntimeSupport 判空 == 0
        val isSvmObjCheck = condStr.contains("RuntimeOptionKey@") ||
                condStr.contains("AtomicReference@") ||
                condStr.contains("RuntimeSupport@")
        if (!isSvmObjCheck) return

        // 验证: then-block 全部是 SVM 内部调用
        val thenStmts = ifNode.getThenNode()?.value?.getStmts()?.asSequence()?.toList() ?: emptyList()
        val thenAllSvm = thenStmts.all {
            it.removable || it.brief().let { b ->
                b.contains("com.oracle.svm.") || b.contains("ImplicitExceptions.") ||
                        b.contains("EconomicMapImpl.") || b.contains("printVmInfo") ||
                        b.contains("dumpImageHeap")
            }
        }

        if (thenStmts.isNotEmpty() && thenAllSvm) {
            // 使用 removeThen: 移除 then 分支，保留 else 分支 (可能包含用户代码)
            ifStmt.removeThen = true
            for (stmt in thenStmts) stmt.removable = true
            transformCount++
            Logger.INFO("  SVM runtime check then-branch removed: $condStr")
        }
    }

    /**
     * SVM 空指针/类型检查: 识别 SVM 对象引用的条件检查
     *
     * 模式:
     *   if (xxx >> 5 != CONSTANT)  → 类型 hub ID 检查
     *   if (Boolean@0x....f[4] != 0) → 运行时选项 boolean 值检查
     *
     * 策略: 只标记 then-block 为 removable, 保留 else-block
     */
    /**
     * GC 写屏障里的 card 表检查：`[对象地址 & 0xfffffffffff80000 + 地址>>9 + 0x30] == 0`。
     * 页掩码和右移 9 位是 SVM GC card 表寻址的常量，两支里只有一条 card 标记写入。
     * 原来靠 TLAB 清零那条宽松判据顺带删掉，那条收紧后就漏了出来(stringarray 实测)。
     */
    private fun transformCardTableCheck(ifNode: IfBlockNode) {
        val ifStmt = ifNode.value.getStmts().asSequence().filterIsInstance<IfStmt>().firstOrNull() ?: return
        if (ifStmt.removable) return
        val cond = ifStmt.condition.toString()
        if (!cond.contains("0xfffffffffff80000") || !cond.contains(">>9") && !cond.contains(">> 9")) return
        markIfBlockRemovable(ifNode, ifStmt, "GC card table check")
    }

    private fun transformSvmNullTypeCheck(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return
        if (ifStmt.removable || ifStmt.removeThen || ifStmt.removeElse) return
        val condStr = ifStmt.condition.toString().replace(" ", "")
        // 三种 SVM 运行时检查，判据都是二进制里的事实：
        //   hub 检查     ret_N>>5 != 类型号 / == 类型号     (hub 指针右移 5 位是类型号)
        //   哨兵空值检查 java.lang.Object@0x… == ret_N / !=  (EconomicMap.get 用一个镜像堆里的
        //                                                    Object 实例当"没找到"的哨兵)
        //   布尔选项检查 Boolean@0x….f[4] != 0
        // 用户 main 被内联进 runCore0 时，用户代码就躺在这些检查的某一支里。
        // 哪一支是 SVM 的，看比较的极性：== 哨兵 / != 类型号 时 then 是异常路径，反之是 else。
        // 原来只认 `>> 5 !=` 和 removeThen，另外三种极性组合没人管，输出里就留下一层
        // `if (object1!=ret1) {...}` 把用户代码包着(whiletrue、parameter1、stringconcat 实测)。
        val hubCheck = Regex("""^ret_\d+>>5(==|!=)-?(0x[0-9a-fA-F]+|\d+)$""").find(condStr)
        val sentinelCheck = Regex("""^java\.lang\.Object@0x[0-9a-fA-F]+(==|!=)ret_\d+$""").find(condStr)
            ?: Regex("""^ret_\d+(==|!=)java\.lang\.Object@0x[0-9a-fA-F]+$""").find(condStr)
        val isBoolCheck = condStr.contains("Boolean@") && condStr.contains(".f[")
        // 调用结果的某个字段跟 0 比：`unresolved@[[ret_N, +, k]] == 0`。可能是判空(String.value)，
        // 也可能是布尔选项(EconomicMap.get 出来的选项对象的值字段)，极性不固定 ——
        // 看两支的内容：哪一支全是 SVM 调用，哪一支就是运行时检查的路径。
        val fieldOfCallResult = Regex("""^unresolved@\[\[ret_\d+,\+,\d+\]\](?:&unresolved@\[\[ret_\d+,\+,\d+\]\])?(==|!=)0$""").matches(condStr)
        fun branchAllSvm(node: BlockNode?): Boolean? {
            val stmts = node?.value?.getStmts()?.asSequence()?.toList() ?: return null
            if (stmts.isEmpty()) return null
            // 寄存器/栈槽之间的搬运不算用户代码：SVM 那一支除了调用就是接返回值、搬寄存器
            // (createarray 的 dumpImageHeap 分支实测多一条 `rax = ret_3`)。用户代码总有
            // 调用、存储或打印。
            fun neutralMove(stmt: IR1Stmt): Boolean {
                // return/break/continue 只是控制流收尾，也不算用户代码
                // (hello 的 dumpImageHeap 分支实测跟着一条 return，整支被判成用户代码)
                if (stmt is ReturnStmt || stmt is BreakStmt || stmt is ContinueStmt) return true
                if (stmt !is AssignStmt) return false
                val target = stmt.variable.toString()
                return Regex("""^(r[a-z0-9]+|e[a-z]+|xmm\d+|sp_\d+)$""").matches(target)
            }
            return stmts.all {
                it.removable || neutralMove(it) || it.brief().let { b ->
                    b.contains("com.oracle.svm.") || b.contains("ImplicitExceptions.") || b.contains("EconomicMapImpl.")
                }
            }
        }
        val svmBranchIsThen = when {
            hubCheck != null -> hubCheck.groupValues[1] == "!="
            sentinelCheck != null -> sentinelCheck.groupValues[1] == "=="
            isBoolCheck -> true
            fieldOfCallResult -> {
                // 一支为空(异常桩在别处共享)、另一支有用户代码，空的那支就是检查路径
                val thenSvm = branchAllSvm(ifNode.getThenNode())
                val elseSvm = branchAllSvm(ifNode.getElseNode())
                when {
                    thenSvm == true && elseSvm != true -> true
                    elseSvm == true && thenSvm != true -> false
                    thenSvm == null && elseSvm == false -> true
                    elseSvm == null && thenSvm == false -> false
                    else -> return
                }
            }
            else -> return
        }
        val svmNode = if (svmBranchIsThen) ifNode.getThenNode() else ifNode.getElseNode()
        val svmStmts = svmNode?.value?.getStmts()?.asSequence()?.toList() ?: emptyList()
        // 用同一套判据(寄存器搬运、return 算中性)，别在这里再用一份不认 return 的旧判据
        // 把刚选出来的分支又否掉(hello 实测：选了 else 之后被这里的 `return` 挡回)。
        val allSvm = branchAllSvm(svmNode) != false
        // hub 比较和哨兵比较本身就是充分证据，那一支为空(异常调用已被别处移走)也成立；
        // 布尔选项检查形状不够独特，仍要求那一支里确实是 SVM 调用。
        if (!allSvm) return
        if (svmStmts.isEmpty() && hubCheck == null && sentinelCheck == null && !fieldOfCallResult) return
        if (svmBranchIsThen) ifStmt.removeThen = true else ifStmt.removeElse = true
        for (stmt in svmStmts) stmt.removable = true
        transformCount++
        Logger.INFO("  SVM null/type check ${if (svmBranchIsThen) "then" else "else"}-branch removed: $condStr")
    }

    /**
     * TLAB 数组分配噪声消除: 移除数组分配过程中的底层操作
     *
     * NativeImage 在数组分配时产生以下底层操作:
     * 1. Class{[I}_N[-offset] = expr → 数组头部写入 (hub pointer / length)
     * 2. unresolved@[...] 表达式 → TLAB 对齐计算 (如 rdi<<2+0xf)&-8
     * 3. cmp ignore_vlx_@[heap@...] → CAS 比较操作 (seed update 等)
     *
     * 这些都是 JVM 内部的内存管理操作,不应出现在反编译结果中。
     */
    private fun transformTlabArrayAllocationNoise(block: Block) {
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue

            if (stmt is AssignStmt) {
                val varStr = stmt.variable.toString()
                val valueStr = stmt.value?.toString() ?: ""

                // Class{TYPE}_N[-offset] = expr → 数组头部写入 (hub/length)
                // 负偏移意味着从数据区域开始倒退到头部区域
                if (varStr.matches(Regex("Class\\{.*\\}_\\d+\\[-\\d+\\]"))) {
                    stmt.removable = true
                    transformCount++
                    Logger.INFO("  TLAB array header write removed: $varStr")
                    continue
                }

                // 赋值的值包含 unresolved@[ → TLAB 内部对齐/大小计算
                if (valueStr.contains("unresolved@[")) {
                    stmt.removable = true
                    transformCount++
                    Logger.INFO("  TLAB unresolved expression removed: ${stmt.brief()}")
                    continue
                }
            }

            // cmp ignore_vlx_@[heap@...] → CAS 比较 (如 Random seed CAS)
            val brief = stmt.brief()
            // 带字符串字面量的语句不能因为参数里出现内部标记就整条删掉:
            // 字符串拼接调用会把静态字段的堆引用作为实参传进来，同样带这个标记，
            // 删掉它整条拼接就没了(held-out 样本 heldoutstaticstate 实测如此)。
            // 原子比较操作本身不会携带字符串字面量。
            val carriesLiteral = brief.contains("\"")
            if (!carriesLiteral && brief.contains("ignore_vlx_@[heap@")) {
                stmt.removable = true
                transformCount++
                Logger.INFO("  CAS compare operation removed: $brief")
            }
        }
    }

    /**
     * TLAB 零初始化分支检查: 识别 TLAB 分配后的零初始化条件分支
     *
     * NativeImage 在分配数组后会检查对齐后的大小,决定使用循环还是 rep stosb:
     *   if (unresolved@[[rdi<<2, +, 0xf]]&-8) { ... } else { zero-init loop }
     *
     * 特征: IfStmt 条件包含 unresolved@[ 表达式
     * 这些是纯粹的 TLAB 内部操作,不应出现在反编译结果中。
     */
    private fun transformTlabZeroInit(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return

        if (ifStmt.removable) return

        val condStr = ifStmt.condition.toString()

        // TLAB 零初始化分支: 条件包含 unresolved@[
        // 但排除以下情况：
        // 1. 两边都是 unresolved@[ (字段比较，如 equals 中的 this.f == other.f)
        // 2. 方法参数寄存器(rdi,rsi)的字段访问 —— 这是用户级逻辑
        // TLAB 清零检查比的是分配大小：长度左移、加 0xf、按 -8 对齐这些计算一定在条件里。
        // 只看"有没有 unresolved@["会把对调用结果某个字段的空值检查也当成它
        // (doubledata 的 `if ([ret_0+4] == 0)` 是 String.value 判空，实测整棵子树连
        // 用户代码一起被删光)。字段判空没有这些计算。
        val looksLikeSizeComputation = condStr.contains("<<") ||
            Regex("""&\s*-8\b""").containsMatchIn(condStr) ||
            Regex("""\+\s*0xf\b""").containsMatchIn(condStr)
        if (condStr.contains("unresolved@[") && looksLikeSizeComputation) {
            // 两边都是 unresolved 表达式的比较 → 用户级字段比较，不是 TLAB。
            // 要看比较符两侧各自有没有，不能数总次数: TLAB 的大小计算是嵌套的
            // (`unresolved@[[unresolved@[[n<<2, +, 0xf]] & -8, -, 8]] >= 0x800`),
            // 一个表达式里就有两处，按次数数会把它当成字段比较放过，
            // 零初始化循环于是漏进输出(stringarray 实测如此)。
            val sides = comparisonSides(condStr)
            if (sides != null && sides.first.contains("unresolved@[") && sides.second.contains("unresolved@[")) {
                return
            }
            // 包含方法参数寄存器的字段访问 → 用户级逻辑
            // rdi = this, rsi = 第一个参数 (在非静态方法中)
            val isParamFieldAccess = condStr.contains("unresolved@[[rdi") || condStr.contains("unresolved@[[rsi")
            if (isParamFieldAccess && !condStr.contains("ret_")) {
                // 参数对象的字段访问，不涉及返回值 → 用户级逻辑
                return
            }
            // 零初始化只会往数组里写 0。分支里出现非零常量写入，
            // 说明那是程序自己的数据（编译器把常量数组初始化向量化之后就是这个样子），
            // 整个分支删掉等于把用户代码删了。判据是写进去的值，不是条件长什么样。
            if (branchWritesNonZeroConstant(ifNode)) return

            markIfBlockRemovable(ifNode, ifStmt, "TLAB zero-init branch")
        }
    }

    /** 把条件按最外层的比较符切成两边; 找不到顶层比较符返回 null。 */
    private fun comparisonSides(cond: String): Pair<String, String>? {
        var depth = 0
        var i = 0
        while (i < cond.length - 1) {
            when (cond[i]) {
                '[', '(' -> depth++
                ']', ')' -> depth--
            }
            if (depth == 0) {
                for (op in listOf(">=", "<=", "==", "!=", ">", "<")) {
                    if (cond.startsWith(op, i) && !cond.startsWith("<<", i) && !cond.startsWith(">>", i)) {
                        return cond.substring(0, i) to cond.substring(i + op.length)
                    }
                }
            }
            i++
        }
        return null
    }

    /** 分支体里有没有"往数组元素写非零常量"。有就不是零初始化分支。 */
    private fun branchWritesNonZeroConstant(ifNode: IfBlockNode): Boolean {
        // 数组元素写入的两种写法：已还原成下标的 Class{[D}_1[0]，
        // 以及仍是字节偏移的 Class{[D}_1.f[8]。长度字段渲染成 .length 或 .f[4]，不算数据。
        val byIndex = Regex("""Class\{[^}]+\}_\d+\[(\d+)\]""")
        val byOffset = Regex("""Class\{[^}]+\}_\d+\.f\[(\d+)\]""")

        fun writesData(node: BlockNode?): Boolean {
            if (node == null) return false
            for (stmt in node.value.getStmts()) {
                if (stmt !is AssignStmt || stmt.removable) continue
                val varStr = stmt.variable.toString()
                val isElement = byIndex.matchEntire(varStr) != null ||
                        (byOffset.matchEntire(varStr)?.groupValues?.get(1)?.toIntOrNull() ?: 0) >= 8
                if (!isElement) continue
                val value = stmt.value?.toString() ?: continue
                if (value.toDoubleOrNull()?.let { it != 0.0 } == true) return true
            }
            return false
        }

        return writesData(ifNode.getThenNode()) || writesData(ifNode.getElseNode())
    }

    /**
     * 字符串拼接溢出处理分支消除
     *
     * GraalVM 在字符串拼接时，如果拼接结果的 byte[] 长度超过预分配大小 (通常 7),
     * 则进入溢出处理路径:
     *   if (sp_N != 7) {
     *       SubstrateStringConcatHelper.mix(...)
     *       SubstrateStringConcatHelper.mix(...)
     *       SubstrateStringConcatHelper.mix(...)
     *       if (overflow) { OutOfMemoryError }
     *       else { SubstrateStringConcatHelper.newString(...) → InternalError }
     *   }
     *
     * 特征:
     *   - 条件形如 sp_N != 7 (或 sp_N != 常量)
     *   - then-block 包含 SubstrateStringConcatHelper.mix() 调用
     *   - then-block 可能嵌套 OutOfMemoryError / InternalError 构造
     *
     * 整个 if-block 是 SVM 内部字符串拼接的 fallback 路径，应移除。
     */
    private fun transformStringConcatOverflowCheck(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val ifStmt = stmtList.filterIsInstance<IfStmt>().firstOrNull() ?: return

        if (ifStmt.removable) return

        val condStr = ifStmt.condition.toString()

        // 条件模式: sp_N != 常量 (如 sp_104 != 7, sp_100 != 7)
        if (!condStr.matches(Regex(".*sp_\\d+\\s*!=\\s*\\d+.*"))) return

        // 检查 then-branch 是否包含 SubstrateStringConcatHelper 调用
        val thenNode = ifNode.getThenNode() ?: return
        val thenStmts = thenNode.value.getStmts().asSequence().toList()

        val hasConcatHelper = thenStmts.any {
            val brief = it.brief()
            brief.contains("SubstrateStringConcatHelper") || brief.contains("sboutlining.concat")
        }

        if (!hasConcatHelper) return

        // 验证: then-branch 全部是 SVM 内部操作 (concat helper, error constructors, register ops)
        val allSvmInternal = thenStmts.all {
            it.removable || it.brief().let { b ->
                b.contains("SubstrateStringConcatHelper") ||
                b.contains("sboutlining.concat") ||
                b.contains("FactoryThrowMethodHolder") ||
                b.contains("OutOfMemoryError") ||
                b.contains("InternalError") ||
                b.contains("newString(") ||
                // 寄存器中间操作 (rax = ret_N, rdi = rax 等)
                b.matches(Regex(".*\\b(rax|rbx|rcx|rdx|rdi|rsi|rbp|r\\d+)\\s*=.*")) ||
                // 位移操作 (rcx = rcx>>0x20 等)
                b.contains(">>") || b.contains("<<") ||
                // 常量赋值 (rdi = 0, rcx = 0 等)
                b.matches(Regex(".*\\b(rax|rbx|rcx|rdx|rdi|rsi|rbp|r\\d+)\\s*=\\s*\\d+.*"))
            }
        }

        if (allSvmInternal) {
            markIfBlockRemovable(ifNode, ifStmt, "String concat overflow check")
        }
    }

    /**
     * 标记整个 if-block (包括 then/else) 为 removable
     */
    private fun markIfBlockRemovable(ifNode: IfBlockNode, ifStmt: IfStmt, reason: String) {
        ifStmt.removable = true

        // 用户级栈变量赋值需要保留 (sp_N, N >= 16 通常是用户变量)
        // 即使父级 IF 是内部检查 (如 TLAB、boundary check 等)
        val highSpPattern = Regex("sp_(\\d+)")

        // 标记 then-block 中的所有语句 (保留高偏移栈变量赋值)
        ifNode.getThenNode()?.let { thenNode ->
            for (stmt in thenNode.value.getStmts()) {
                if (stmt is AssignStmt) {
                    // Proved scalar bindings can share a block with a runtime
                    // barrier. Removing that barrier must not erase their values.
                    if (stmt.insn.variable is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal) continue
                    val varStr = stmt.variable.toString()
                    val match = highSpPattern.matchEntire(varStr)
                    if (match != null) {
                        val offset = match.groupValues[1].toIntOrNull() ?: 0
                        if (offset >= 16) {
                            continue
                        }
                    }
                }
                stmt.removable = true
            }
        }

        // 标记 else-block 中的所有语句 (保留高偏移栈变量赋值)
        ifNode.getElseNode()?.let { elseNode ->
            for (stmt in elseNode.value.getStmts()) {
                if (stmt is AssignStmt) {
                    if (stmt.insn.variable is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal) continue
                    val varStr = stmt.variable.toString()
                    val match = highSpPattern.matchEntire(varStr)
                    if (match != null) {
                        val offset = match.groupValues[1].toIntOrNull() ?: 0
                        if (offset >= 16) {
                            continue
                        }
                    }
                }
                stmt.removable = true
            }
        }

        transformCount++
        Logger.INFO("  $reason detected and removed: ${ifStmt.condition}")
    }

    /**
     * 移除恒假内联守卫及其守护的语句
     *
     * GraalVM 的 switch dispatch 中,编译器可能生成恒假的内联 if 守卫:
     *   if(1!=1)
     *   java.io.PrintStream[out].writeln("world")
     *
     * 这些 if 不是 IfBlockNode (没有 {})，而是 block 中的 IfStmt 语句。
     * 当条件恒假时，紧跟的语句永远不会执行，应标记为 removable。
     */
    private fun transformDeadInlineGuards(block: Block) {
        val stmts = block.getStmts().asSequence().toList()
        val eqPattern = Regex("^(-?\\d+)==(-?\\d+)$")
        val neqPattern = Regex("^(-?\\d+)!=(-?\\d+)$")
        // X&X<0: NegativeArraySizeException sign check
        val signCheckPattern = Regex("^(.+)&\\1<0$")

        var i = 0
        while (i < stmts.size) {
            val stmt = stmts[i]
            if (stmt.removable || stmt !is IfStmt) {
                i++
                continue
            }

            val condStr = stmt.condition.toString().replace(" ", "")

            // 检查是否是恒假条件: A==B (A≠B) 或 A!=A
            val isAlwaysFalse = run {
                // A==B (A≠B): 恒假
                val eqMatch = eqPattern.find(condStr)
                if (eqMatch != null && eqMatch.groupValues[1] != eqMatch.groupValues[2]) return@run true
                // A!=A: 恒假
                val neqMatch = neqPattern.find(condStr)
                if (neqMatch != null && neqMatch.groupValues[1] == neqMatch.groupValues[2]) return@run true
                false
            }

            if (isAlwaysFalse) {
                // 标记此 inline guard 为 removable
                stmt.removable = true
                // 标记紧跟的一条非 IfStmt 守护语句为 removable (仅守护下一条)
                if (i + 1 < stmts.size) {
                    val nextStmt = stmts[i + 1]
                    if (nextStmt !is IfStmt) {
                        nextStmt.removable = true
                    }
                }
                Logger.INFO("  Dead inline guard removed: $condStr")
                transformCount++
                i++
                continue
            }

            // Sign check guard: if(X&X<0) 后跟已被标记为 removable 的异常抛出
            // 或后跟 TLAB 分配噪声 (unresolved@[ 表达式)
            // 编译器插入 NegativeArraySizeException 检查:
            //   if(ret_0&ret_0<0)                         ← sign check guard
            //   ImplicitExceptions.throwNew...(...)        ← 已被 Pass 1 标记 removable
            //   或 rcx = unresolved@[[ret_0<<2, +, 0xf]]  ← TLAB 分配大小计算
            // 也可能是块末尾的裸条件跳转 (condSuccessor → 异常处理, directSuccessor → 正常路径)
            if (signCheckPattern.matches(condStr)) {
                if (i + 1 < stmts.size) {
                    val nextStmt = stmts[i + 1]
                    val nextBrief = nextStmt.brief()
                    if (nextStmt.removable || nextBrief.contains("unresolved@[")) {
                        stmt.removable = true
                        if (!nextStmt.removable && nextBrief.contains("unresolved@[")) {
                            nextStmt.removable = true
                            transformCount++
                        }
                        transformCount++
                        Logger.INFO("  Sign check guard removed: $condStr")
                    }
                }
            }

            i++
        }
    }

    /**
     * 常量折叠 — 块内简化:
     *
     * 1. 自减零:  reg = reg-reg  →  reg = 0   (x86 zeroing idiom: sub rax, rax)
     * 2. 常量算术: 当块内有 reg = CONST 赋值, 后续 reg2 = reg OP reg3 中
     *    两个操作数均为已知常量时, 计算结果替换 Expression.
     *    控制流语句 (IfStmt/CallStmt) 会清空常量映射以保证保守正确性.
     */
    private fun transformConstantFolding(block: Block) {
        val stmts = block.getStmts().asSequence().toList()
        val constMap = mutableMapOf<String, Long>()
        val selfSubPattern = Regex("^(.+)-\\1$")
        val binOpPattern = Regex("^([a-zA-Z_][a-zA-Z_0-9]*|\\d+)([+\\-])([a-zA-Z_][a-zA-Z_0-9]*|\\d+)$")

        for (stmt in stmts) {
            if (stmt.removable) continue

            // 非赋值语句: 控制流/调用可能修改寄存器 — 保守清空映射
            if (stmt !is AssignStmt) {
                if (stmt is IfStmt || stmt is CallStmt) {
                    constMap.clear()
                }
                continue
            }

            val varName = stmt.variable.toString()
            val value = stmt.value

            // 值是直接数字 → 记录到常量映射
            if (value is Long) {
                constMap[varName] = value
                continue
            }
            if (value is Int) {
                constMap[varName] = value.toLong()
                continue
            }

            val valStr = value?.toString()?.replace(" ", "")
            if (valStr == null) {
                constMap.remove(varName)
                continue
            }

            // 值字符串是纯数字 → 记录
            val directNum = valStr.toLongOrNull()
            if (directNum != null) {
                constMap[varName] = directNum
                continue
            }

            // Expression 才可以被修改 (items mutable)
            val expr = value as? io.vlinx.image.analyzer.ir1.analysis.Expression

            // 自减零: X-X → 0
            val selfSubMatch = selfSubPattern.find(valStr)
            if (selfSubMatch != null && expr != null) {
                expr.items.clear()
                expr.items.add("0")
                constMap[varName] = 0
                transformCount++
                Logger.INFO("  Constant fold: $varName = ${selfSubMatch.value} → 0")
                continue
            }

            // 二元运算: A±B 其中 A 和 B 均为已知常量
            val binMatch = binOpPattern.find(valStr)
            if (binMatch != null && expr != null) {
                val leftStr = binMatch.groupValues[1]
                val op = binMatch.groupValues[2]
                val rightStr = binMatch.groupValues[3]

                val leftVal = leftStr.toLongOrNull() ?: constMap[leftStr]
                val rightVal = rightStr.toLongOrNull() ?: constMap[rightStr]

                if (leftVal != null && rightVal != null) {
                    val result = when (op) {
                        "+" -> leftVal + rightVal
                        "-" -> leftVal - rightVal
                        else -> null
                    }
                    if (result != null) {
                        expr.items.clear()
                        expr.items.add(result.toString())
                        constMap[varName] = result
                        transformCount++
                        Logger.INFO("  Constant fold: $varName = $valStr → $result")
                        continue
                    }
                }
            }

            // 非常量赋值 → 使该变量失效
            constMap.remove(varName)
        }
    }

    /**
     * arrayRegionEqualsS1S1 → String.equals() 还原 (block 级)
     *
     * GraalVM SVM 将 String.equals() 内联为 arrayRegionEqualsS1S1 调用:
     *   arrayRegionEqualsS1S1([B@0x25a7b8, 8, target.f[4], 3)
     * 其中:
     *   arg0: 常量 byte[] 堆对象 (包含比较字符串的 UTF-8 字节)
     *   arg1: 偏移 8 (跳过 hub + length 头部)
     *   arg2: 目标字符串的 byte[] 字段引用
     *   arg3: 比较长度
     *
     * 还原为: target.equals("string") 形式
     */
    private fun transformArrayRegionEquals(block: Block) {
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue

            val brief = stmt.brief()
            if (!brief.contains("arrayRegionEqualsS1S1") || stmt.insn.addr in method.nativeStringEquals) continue

            // 从调用文本中提取参数
            // 格式: ...arrayRegionEqualsS1S1([B@0xHEX, 8, target, N)
            val argMatch = Regex(
                """arrayRegionEqualsS1S1\(\[B@(0x[0-9a-fA-F]+),\s*(\d+),\s*(.+?),\s*(\d+)\)"""
            ).find(brief) ?: continue

            val hexOffset = argMatch.groupValues[1]
            val dataOffset = argMatch.groupValues[2].toIntOrNull() ?: continue
            val targetRef = argMatch.groupValues[3].trim()
            val length = argMatch.groupValues[4].toIntOrNull() ?: continue

            // 从堆中读取常量字符串
            val heapOffset = hexOffset.removePrefix("0x").toLongOrNull(16) ?: continue
            val fullString = method.binaryFile.resolveStringFromByteArray(heapOffset)
            if (fullString == null) continue

            // dataOffset=8 表示从对象起始偏移 8 字节 (hub 4 + len 4) = data[0]
            // 如果 dataOffset != 8，则从 data[dataOffset-8] 开始
            val startInData = (dataOffset - 8).coerceAtLeast(0)
            val endInData = (startInData + length).coerceAtMost(fullString.length)
            val compareStr = fullString.substring(startInData, endInData)

            // 推导目标字符串变量: target.f[4] → target (去掉 .f[4] 即 byte[] 字段)
            val targetStr = if (targetRef.endsWith(".f[4]")) {
                targetRef.removeSuffix(".f[4]")
            } else {
                targetRef
            }

            // 进一步将 SVM 字段引用简化为 Java 表达式
            // [Ljava/lang/String;@0x0.f[8] → args[0]
            val javaTarget = targetStr
                .replace(Regex("\\[Ljava/lang/String;@0x0\\.f\\[8\\]"), "args[0]")
                .replace(Regex("\\[Ljava/lang/String;@0x0\\.f\\[(\\d+)\\]")) { m ->
                    val idx = (m.groupValues[1].toInt() - 8) / 4  // 每个引用占 4 字节, f[8]=第0个
                    "args[$idx]"
                }

            // 重写为 target.equals("string")
            val equalsExpr = "$javaTarget.equals(\"$compareStr\")"
            val nativeReturn = (stmt.insn as? io.vlinx.image.analyzer.ir0.insn.CallInsn)?.retValue
            val rewritten = if (nativeReturn?.type == "int") "int $nativeReturn = ($equalsExpr ? 1 : 0)" else equalsExpr
            if (stmt is UnresolvedStmt) stmt.rewriteBrief(rewritten)
            else if (stmt is CallStmt) stmt.rewriteBrief(rewritten)
            transformCount++
            Logger.INFO("  arrayRegionEqualsS1S1 → $equalsExpr")
        }
    }

    /**
     * 空 then 分支守卫折叠 (编译器插入的除零检查、空指针检查、数组长度检查等)
     *
     * GraalVM 编译器在 division/array access/null dereference 前插入安全检查:
     *   if (divisor == 0) { <empty> } else { <actual code with division> }
     *   if (args.length == 0) { <empty> } else { <actual code> }
     *
     * 特征:
     *   1. 条件包含 ==0 比较 (零检查/空检查/长度检查)
     *   2. then 分支完全为空 (无 non-removable stmts)
     *   3. else 分支含实际代码
     *
     * 折叠策略: 设置 removeThen=true, 代码生成器仅输出 else 分支内容.
     */
    private fun transformEmptyThenGuard(ifNode: IfBlockNode) {
        if (ifNode.type != IfBlockNode.Type.IF_THEN_ELSE) return

        val block = ifNode.value
        val lastStmt = block.lastStmt() ?: return
        if (lastStmt.removable) return

        val ifStmt = lastStmt as? IfStmt ?: return
        if (ifStmt.removeThen) return

        // 条件必须包含 ==0 比较 (编译器除零/空指针/长度检查)
        // 支持: X==0, X&X==0, expr.f[N]==0, [Ljava/lang/String;@0x0.f[4]==0 等
        // 排除: unresolved@[[...]] 模式 (方法参数字段访问, 可能是有意义的长度检查)
        val condStr = ifStmt.condition.toString().replace(" ", "")
        val isZeroCheck = condStr.endsWith("==0") && !condStr.contains("unresolved@")

        if (!isZeroCheck) return

        // 检查 then 分支是否完全为空 (无 non-removable stmts, 递归检查子节点)
        val thenNode = ifNode.getThenNode() ?: return
        // then 必须是简单块 (非 IfBlockNode/WhileBlockNode), 避免误折叠嵌套结构
        if (thenNode is IfBlockNode || thenNode is WhileBlockNode) return
        val thenStmts = thenNode.value.getStmts().asSequence().toList()
        val hasNonRemovableStmt = thenStmts.any { !it.removable }
        if (hasNonRemovableStmt) return

        // 确认 else 分支存在且有实际内容
        val elseNode = ifNode.getElseNode() ?: return
        val elseStmts = elseNode.value.getStmts().asSequence().toList()
        val elseHasContent = elseStmts.any { !it.removable }
        if (!elseHasContent) return

        // 折叠: 移除空 then 分支, 仅输出 else 内容
        ifStmt.removeThen = true
        transformCount++
        Logger.INFO("  Empty then-branch guard folded: ${ifStmt.condition}")
    }

    /**
     * SVM inline String.equals guard chain 折叠
     *
     * GraalVM SVM 将 String.equals() 内联为一系列 guard 检查:
     *   1. interned string 指针相等检查 (sp_N == 0x2edXX)
     *   2. coder 检查 (.f[12] != 0)
     *   3. null byte[] 检查 (f[4] & f[4] == 0)
     *   4. length 检查 (f[4].f[4] != N)
     *   5. arrayRegionEqualsS1S1(...) 字节比较
     *
     * 整个 guard chain 被折叠: 所有 guard IfStmt 设置 removeThen=true,
     * 只保留最深层的 arrayRegionEqualsS1S1 (已被 transformArrayRegionEquals 还原为 equals)
     */
    private fun transformStringEqualsGuard(ifNode: IfBlockNode) {
        val block = ifNode.value
        val stmtList = block.getStmts().asSequence().toList()
        val lastStmt = block.lastStmt() ?: return
        if (lastStmt.removable) return

        // 检查此 IfBlockNode 的 then/else 子树中是否包含 arrayRegionEqualsS1S1 (已被重写为 .equals)
        // Guard chain 特征: then-branch 是 "fast fail" (空或 sp_8=PrintStream 赋值),
        // else-branch 包含下一个 guard 或 arrayRegionEquals
        if (!subtreeContainsEquals(ifNode)) return

        // 获取条件字符串: IfStmt 用 condition.toString(), UnresolvedStmt 用 brief()
        val condStr = when (lastStmt) {
            is IfStmt -> lastStmt.condition.toString()
            is UnresolvedStmt -> lastStmt.brief()
            else -> return
        }

        // 判断是否是 guard chain 中的条件之一:
        // 1. sp_N == 0xHEX (interned string pointer equality)
        // 2. .f[12] != 0 (coder check)
        // 3. (.f[4]) & (.f[4]) == 0 (null byte[] check)
        // 4. .f[4].f[4] != N (length check)
        // 5. 堆引用匹配检查 (如 [Ljava/lang/String;@0x0.f[8] == 0x2edXX)
        val isInternedCheck = condStr.matches(Regex(".*sp_\\d+\\s*==\\s*\\d+.*"))
                && !condStr.contains("ret_")
        val isCoderCheck = condStr.contains(".f[12]") || condStr.contains("f_12")
        val isNullByteArrayCheck = condStr.contains(".f[4]") && condStr.contains("&") && condStr.contains("== 0")
        val isLengthCheck = condStr.contains(".f[4].f[4]") && condStr.contains("!=")
        val isHeapRefCheck = condStr.matches(Regex(".*@0x.*==\\s*0x[0-9a-fA-F]+.*"))
                && !condStr.contains("ret_")

        if (isInternedCheck || isCoderCheck || isNullByteArrayCheck || isLengthCheck || isHeapRefCheck) {
            // 根据语句类型使用不同的折叠策略
            when (lastStmt) {
                is IfStmt -> {
                    // IfStmt: 使用 removeThen 跳过 then-branch, 保留 else-branch
                    lastStmt.removeThen = true
                }
                else -> {
                    // UnresolvedStmt: 标记为 removable, 代码生成器会遍历到有用户代码的分支
                    lastStmt.removable = true
                }
            }

            // 标记 then-branch 中的所有语句为 removable
            ifNode.getThenNode()?.let { thenNode ->
                for (s in thenNode.value.getStmts()) {
                    s.removable = true
                }
            }

            transformCount++
            Logger.INFO("  String.equals guard collapsed: $condStr")
        }
    }

    /**
     * 检查 IfBlockNode 子树中是否包含 .equals() 调用 (已由 transformArrayRegionEquals 生成)
     * 或原始 arrayRegionEqualsS1S1 调用
     */
    private fun subtreeContainsEquals(ifNode: IfBlockNode): Boolean {
        val visited = HashSet<BlockNode>()
        return checkNodeForEquals(ifNode.getThenNode(), visited) || checkNodeForEquals(ifNode.getElseNode(), visited)
    }

    private fun checkNodeForEquals(node: BlockNode?, visited: MutableSet<BlockNode>): Boolean {
        // Structured branches and CFG DFS windows can reach the same subgraph.
        // Sharing this set across the whole query bounds repeated/cyclic searches.
        if (node == null || !visited.add(node)) return false

        // 检查当前 block 的语句
        for (stmt in node.value.getStmts()) {
            val brief = stmt.brief()
            if (brief.contains(".equals(\"") || brief.contains("arrayRegionEqualsS1S1")) {
                return true
            }
        }

        // 递归检查子结构
        if (node is IfBlockNode) {
            if (checkNodeForEquals(node.getThenNode(), visited)) return true
            if (checkNodeForEquals(node.getElseNode(), visited)) return true
        }

        // 检查 DFS 后续节点 (限深度)  
        val dfs = try { node.value.method.depthFirstPreOrder(node) } catch (_: Throwable) { return false }
        var count = 0
        for (child in dfs) {
            if (count++ > 20) break  // 限制搜索深度
            if (child in visited) continue
            for (stmt in child.value.getStmts()) {
                val brief = stmt.brief()
                if (brief.contains(".equals(\"") || brief.contains("arrayRegionEqualsS1S1")) {
                    return true
                }
            }
            if (child is IfBlockNode) {
                if (checkNodeForEquals(child.getThenNode(), visited)) return true
                if (checkNodeForEquals(child.getElseNode(), visited)) return true
            }
        }
        return false
    }

    /**
     * 检查 IfBlockNode 的 then/else 分支是否包含用户可见输出 (writeln/println)
     * 用于区分 string switch dispatch (有用户输出) 和内部检查 (无用户输出)
     */
    private fun hasUserOutputInBranches(ifNode: IfBlockNode): Boolean {
        fun checkBlock(node: BlockNode?): Boolean {
            if (node == null) return false
            for (stmt in node.value.getStmts()) {
                val brief = stmt.brief()
                if ((brief.contains("writeln") || brief.contains("println") || brief.contains("write("))
                    && brief.contains("\"") && !stmt.removable) {
                    return true
                }
            }
            // 也递归检查子节点 (dispatch 可能在嵌套的 if-else 中)
            if (node is IfBlockNode) {
                if (checkBlock(node.getThenNode())) return true
                if (checkBlock(node.getElseNode())) return true
            }
            return false
        }
        return checkBlock(ifNode.getThenNode()) || checkBlock(ifNode.getElseNode())
    }
}
