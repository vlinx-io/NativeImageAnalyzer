package io.vlinx.image.analyzer.meta.svm

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.logging.Logger
import java.util.TreeMap


/**
 * SVM 方法映射表：建立 代码地址 → (className, methodName) 的映射。
 *
 * 整合 SVMHeapScanner（定位 ImageCodeInfo）和 SVMCodeInfoDecoder（解析 IP → methodId 映射）。
 *
 * 支持两种模式：
 * - GraalVM 21（无 methodTable）：methodId 直接作为 frameInfoSourceClasses/Names 的索引
 * - GraalVM 新版（有 methodTable）：先用 SVMMethodTable 解码 methodId → (classIndex, nameIndex)
 *
 * 使用方式：
 * 1. 构造时传入 BinaryFile
 * 2. 调用 build() 执行全部解析
 * 3. 通过 getMethodName(addr) 查询任意代码地址对应的 Java 方法名
 * 4. 通过 getInlineStack(addr) 查询特定 IP 的内联调用栈
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class SVMMethodMapping(private val binaryFile: BinaryFile) {

    /**
     * 方法信息
     */
    data class MethodInfo(
        val address: Long,
        val className: String,
        val methodName: String,
        val methodId: Int
    ) {
        val qualifiedName: String
            get() = if (className.isNotBlank()) "$className.$methodName" else methodName

        val shortClassName: String
            get() {
                val dotIndex = className.lastIndexOf('.')
                return if (dotIndex >= 0) className.substring(dotIndex + 1) else className
            }

        val shortQualifiedName: String
            get() = if (shortClassName.isNotBlank()) "$shortClassName.$methodName" else methodName
    }

    /**
     * 已解析的内联帧（从 InlineFrame 的索引解析为实际类名和方法名）
     */
    data class ResolvedInlineFrame(
        val className: String,
        val methodName: String,
        val sourceLineNumber: Int,
        /** 编码后的字节码位置(bci << 2 加两位标志)；-1 为未知。不参与相等比较 */
        val encodedBci: Long = -1
    ) {
        /** 字节码位置；未知为 -1 */
        val bci: Int get() = if (encodedBci < 0) -1 else ((encodedBci shr 2) - ENCODED_BCI_ADDEND).toInt()
        companion object {
            /** GraalVM FrameInfoDecoder.ENCODED_BCI_ADDEND：编码时 bci 加上它再左移 2 位 */
            private const val ENCODED_BCI_ADDEND = 4
        }
        override fun equals(other: Any?) = other is ResolvedInlineFrame && other.className == className && other.methodName == methodName && other.sourceLineNumber == sourceLineNumber
        override fun hashCode() = (className.hashCode() * 31 + methodName.hashCode()) * 31 + sourceLineNumber
        val qualifiedName: String
            get() = if (className.isNotBlank()) "$className.$methodName" else methodName

        val shortClassName: String
            get() {
                val dotIndex = className.lastIndexOf('.')
                return if (dotIndex >= 0) className.substring(dotIndex + 1) else className
            }

        val shortQualifiedName: String
            get() = if (shortClassName.isNotBlank()) "$shortClassName.$methodName" else methodName
    }

    // 按地址排序的方法映射表（用 TreeMap 支持范围查询）
    private val methodMap = TreeMap<Long, MethodInfo>()

    // 所有 IP 条目（按地址排序，用于内联栈查询）
    private var allIPEntries: List<SVMCodeInfoDecoder.IPEntry> = emptyList()
    private var ipAddresses: LongArray = LongArray(0)
    private var exceptionIPEntries: List<SVMCodeInfoDecoder.IPEntry> = emptyList()
    private var exceptionIPAddresses: LongArray = LongArray(0)

    // 解码器引用（build 之后可用，用于按需解码内联栈）
    private var decoder: SVMCodeInfoDecoder? = null

    /** 获取内部解码器引用（调试用） */
    fun getDecoder(): SVMCodeInfoDecoder? {
        if (!built) build()
        return decoder
    }

    // 解析状态
    private var built = false

    // 解析出的字段（build 之后可用）
    private var fields: SVMHeapScanner.ImageCodeInfoFields? = null

    // 原始入口点数据（build 之后可用，用于索引级交叉引用）
    private var entryPoints: List<SVMCodeInfoDecoder.MethodEntryPoint> = emptyList()

    /**
     * 执行完整的元数据提取流程
     *
     * @return 成功提取的方法映射数量
     */
    fun build(): Int {
        if (built) return methodMap.size

        Logger.INFO("=== Building SVM Method Mapping ===")

        // Step 1: 扫描堆，定位 ImageCodeInfo 并提取字段
        val scanner = SVMHeapScanner(binaryFile)
        val extractedFields = scanner.probeAndExtractFields()

        if (extractedFields == null) {
            Logger.WARN("Failed to extract ImageCodeInfo fields from heap")
            built = true
            return 0
        }

        fields = extractedFields

        Logger.INFO("classNames: ${extractedFields.classNames.size}, " +
                "memberNames: ${extractedFields.memberNames.size}, " +
                "hasMethodTable: ${extractedFields.hasMethodTable}")

        // 打印一些示例名称（调试用）
        if (extractedFields.classNames.isNotEmpty()) {
            Logger.INFO("Sample class names:")
            extractedFields.classNames.take(10).forEachIndexed { i, name ->
                if (name.isNotBlank()) Logger.INFO("  [$i] $name")
            }
        }
        if (extractedFields.memberNames.isNotEmpty()) {
            Logger.INFO("Sample method names:")
            extractedFields.memberNames.take(10).forEachIndexed { i, name ->
                if (name.isNotBlank()) Logger.INFO("  [$i] $name")
            }
        }

        // Step 2: 解析 codeInfoEncodings，建立 IP → methodId 映射
        val codeStartAddr = getCodeStartAddr()
        if (codeStartAddr <= 0) {
            Logger.WARN("Cannot determine code start address, skipping IP → method mapping")
            built = true
            return 0
        }

        val methodTableResolver: ((Int) -> Pair<Int, Int>?)? =
            if (extractedFields.hasMethodTable && extractedFields.methodTableData.isNotEmpty()) {
                val entries = SVMMethodTable(
                    methodTableData = extractedFields.methodTableData,
                    classNames = extractedFields.classNames,
                    memberNames = extractedFields.memberNames,
                    methodTableFirstId = extractedFields.methodTableFirstId
                ).decode()
                val byId = HashMap<Int, Pair<Int, Int>>(entries.size * 2)
                for (e in entries) {
                    byId[e.methodId] = e.classIndex to e.nameIndex
                }
                { id -> byId[id] }
            } else null

        val decoder = SVMCodeInfoDecoder(
            codeInfoIndex = extractedFields.codeInfoIndex,
            codeInfoEncodings = extractedFields.codeInfoEncodings,
            frameInfoEncodings = extractedFields.frameInfoEncodings,
            codeStartAddr = codeStartAddr,
            methodTableResolver = methodTableResolver,
            methodTableFirstId = extractedFields.methodTableFirstId
        )
        this.decoder = decoder
        this.referenceMapEncoding = extractedFields.referenceMapEncoding

        val decodedEntryPoints = decoder.extractMethodEntryPoints()
        this.entryPoints = decodedEntryPoints
        Logger.INFO("Extracted ${decodedEntryPoints.size} method entry points from codeInfoEncodings")

        // 提取所有 IP 条目（用于内联栈查询）
        val rawIPEntries = decoder.extractAllIPEntries()
        var sorted = true
        for (i in 1 until rawIPEntries.size) {
            if (rawIPEntries[i].absoluteAddress < rawIPEntries[i - 1].absoluteAddress) {
                sorted = false
                break
            }
        }
        val orderedIPEntries = if (sorted) rawIPEntries else rawIPEntries.sortedBy { it.absoluteAddress }
        this.allIPEntries = orderedIPEntries
        this.ipAddresses = LongArray(orderedIPEntries.size) { orderedIPEntries[it].absoluteAddress }
        val exEntries = orderedIPEntries.filter { it.exceptionOffset != 0 }
        this.exceptionIPEntries = exEntries
        this.exceptionIPAddresses = LongArray(exEntries.size) { exEntries[it].absoluteAddress }
        Logger.INFO("Extracted ${allIPEntries.size} total IP entries (${exEntries.size} with exception handlers) for inline stack support")

        // Step 3: 建立地址 → 方法名映射
        if (extractedFields.hasMethodTable) {
            // GraalVM 新版：通过 methodTable 解码
            buildWithMethodTable(extractedFields, decodedEntryPoints)
        } else {
            // GraalVM 21：methodId 直接作为 classNames/memberNames 的索引
            buildDirectIndex(extractedFields, decodedEntryPoints)
        }

        built = true

        Logger.INFO("=== SVM Method Mapping built: ${methodMap.size} address mappings ===")

        // 打印一些已映射的方法
        if (methodMap.isNotEmpty()) {
            Logger.INFO("Sample mapped methods:")
            methodMap.entries.take(20).forEach { (addr, info) ->
                Logger.INFO("  0x${addr.toString(16)}: ${info.qualifiedName}")
            }
        }

        return methodMap.size
    }

    /**
     * GraalVM 21 模式：sourceClassIndex / sourceMethodNameIndex 作为
     * frameInfoSourceClasses / frameInfoSourceMethodNames 的索引。
     *
     * SVMCodeInfoDecoder 从 frameInfoEncodings 中解码每个方法入口的
     * sourceClassIndex 和 sourceMethodNameIndex（它们是独立的索引值，
     * 并非相同的 methodId）。
     */
    private fun buildDirectIndex(
        fields: SVMHeapScanner.ImageCodeInfoFields,
        entryPoints: List<SVMCodeInfoDecoder.MethodEntryPoint>
    ) {
        var resolvedCount = 0
        var outOfRange = 0

        for (ep in entryPoints) {
            val classIdx = ep.sourceClassIndex
            val methodIdx = ep.sourceMethodNameIndex
            if (classIdx < 0 || methodIdx < 0) continue

            val className = if (classIdx < fields.classNames.size) {
                fields.classNames[classIdx]
            } else {
                outOfRange++
                continue
            }

            val methodName = if (methodIdx < fields.memberNames.size) {
                fields.memberNames[methodIdx]
            } else {
                outOfRange++
                continue
            }

            if (className.isNotBlank() && methodName.isNotBlank()) {
                methodMap[ep.absoluteAddress] = MethodInfo(
                    address = ep.absoluteAddress,
                    className = className,
                    methodName = methodName,
                    methodId = -1  // GraalVM 21 doesn't use a single methodId
                )
                resolvedCount++
            }
        }

        Logger.INFO("Direct index: resolved $resolvedCount method addresses, " +
                "$outOfRange out of range")
    }

    /**
     * GraalVM 新版模式：通过 methodTable 解码 methodId → (classIndex, nameIndex)
     *
     * 注意：即使有 methodTable，codeInfoEncodings 中的 sourceClassIndex 和
     * sourceMethodNameIndex 仍然可以直接使用。methodTable 是另一种冗余映射。
     * 这里优先使用从 frameInfoEncodings 解码出的 sourceClassIndex/sourceMethodNameIndex。
     */
    private fun buildWithMethodTable(
        fields: SVMHeapScanner.ImageCodeInfoFields,
        entryPoints: List<SVMCodeInfoDecoder.MethodEntryPoint>
    ) {
        // 对于新版 GraalVM，也可以直接使用 sourceClassIndex/sourceMethodNameIndex
        var resolvedCount = 0
        var outOfRange = 0

        for (ep in entryPoints) {
            val classIdx = ep.sourceClassIndex
            val methodIdx = ep.sourceMethodNameIndex
            if (classIdx < 0 || methodIdx < 0) continue

            val className = if (classIdx < fields.classNames.size) {
                fields.classNames[classIdx]
            } else {
                outOfRange++
                continue
            }

            val methodName = if (methodIdx < fields.memberNames.size) {
                fields.memberNames[methodIdx]
            } else {
                outOfRange++
                continue
            }

            if (className.isNotBlank() && methodName.isNotBlank()) {
                methodMap[ep.absoluteAddress] = MethodInfo(
                    address = ep.absoluteAddress,
                    className = className,
                    methodName = methodName,
                    methodId = -1
                )
                resolvedCount++
            }
        }

        Logger.INFO("MethodTable path: resolved $resolvedCount method addresses, " +
                "$outOfRange out of range")
    }

    /**
     * 根据代码地址查找方法名。
     *
     * 使用 TreeMap 的 floorEntry 进行范围匹配：
     * 如果精确地址没有映射，找到该地址之前最近的方法入口。
     *
     * @param addr 代码中的绝对地址
     * @return 方法信息，或 null 如果没有映射
     */
    private val frameSizeByAddr: Map<Long, Long> by lazy {
        entryPoints.filter { it.totalFrameSize >= 0 }.associate { it.absoluteAddress to it.totalFrameSize }
    }

    /**
     * 方法起始地址 → 编译器记录的栈帧总大小(含返回地址)。
     * 栈上实参的位置就是它加 8k；没记录的方法返回 null，调用方不要猜。
     */
    fun getTotalFrameSize(addr: Long): Long? {
        if (!built) build()
        return frameSizeByAddr[addr]
    }

    fun getMethodInfo(addr: Long): MethodInfo? {
        if (!built) build()

        // 精确匹配
        methodMap[addr]?.let { return it }

        // 范围匹配：找到 addr 之前最近的方法
        val entry = methodMap.floorEntry(addr)
        if (entry != null) {
            // 验证地址在合理范围内（不超过方法最大大小限制）
            val maxMethodSize = 1024 * 1024  // 1MB 上限
            if (addr - entry.key < maxMethodSize) {
                return entry.value
            }
        }

        return null
    }

    /**
     * 根据代码地址获取全限定方法名
     */
    fun getMethodName(addr: Long): String? {
        return getMethodInfo(addr)?.qualifiedName
    }

    /**
     * 获取所有已映射的方法（只有地址映射的）
     */
    fun getMappedMethods(): Map<Long, MethodInfo> = methodMap

    private val methodsByClassIndex: Map<String, List<MethodInfo>> by lazy {
        if (!built) build()
        methodMap.values.groupBy { it.className }
    }

    private val methodsByClassAndNameIndex: Map<Pair<String, String>, List<MethodInfo>> by lazy {
        if (!built) build()
        methodMap.values.groupBy { it.className to it.methodName }
    }

    private val methodsByQualifiedNameIndex: Map<String, List<MethodInfo>> by lazy {
        if (!built) build()
        methodMap.values.groupBy { it.qualifiedName }
    }

    fun methodsOfClass(className: String): List<MethodInfo> = methodsByClassIndex[className].orEmpty()

    fun methodsOf(className: String, methodName: String): List<MethodInfo> =
        methodsByClassAndNameIndex[className to methodName].orEmpty()

    fun methodsByQualifiedName(qualifiedName: String): List<MethodInfo> =
        methodsByQualifiedNameIndex[qualifiedName].orEmpty()

    private fun lowerBound(arr: LongArray, target: Long): Int {
        var lo = 0
        var hi = arr.size
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (arr[mid] < target) lo = mid + 1 else hi = mid
        }
        return lo
    }

    /** O(log N) range query for IP entries with absoluteAddress in [startAddr, endAddr). */
    fun ipEntriesInRange(startAddr: Long, endAddr: Long): List<SVMCodeInfoDecoder.IPEntry> {
        if (!built) build()
        if (startAddr >= endAddr || allIPEntries.isEmpty()) return emptyList()
        val from = lowerBound(ipAddresses, startAddr)
        if (from >= allIPEntries.size || ipAddresses[from] >= endAddr) return emptyList()
        val to = lowerBound(ipAddresses, endAddr)
        return allIPEntries.subList(from, to)
    }

    /** O(log N) range query for IP entries with exceptionOffset != 0 and absoluteAddress in [startAddr, endAddr). */
    fun exceptionIPEntriesInRange(startAddr: Long, endAddr: Long): List<SVMCodeInfoDecoder.IPEntry> {
        if (!built) build()
        if (startAddr >= endAddr || exceptionIPEntries.isEmpty()) return emptyList()
        val from = lowerBound(exceptionIPAddresses, startAddr)
        if (from >= exceptionIPEntries.size || exceptionIPAddresses[from] >= endAddr) return emptyList()
        val to = lowerBound(exceptionIPAddresses, endAddr)
        return exceptionIPEntries.subList(from, to)
    }

    /** O(1) exact IP entry existence check. */
    fun hasIPEntryAt(addr: Long): Boolean {
        if (!built) build()
        return ipEntryByAddress.containsKey(addr)
    }

    /**
     * 获取 SVM 中下一个方法的起始地址，用于推算当前方法的真实大小上限。
     * 若无下一个方法，返回 -1。
     */
    fun getNextMethodAddr(addr: Long): Long {
        if (!built) build()
        return methodMap.higherKey(addr) ?: -1L
    }

    /**
     * 获取解析出的 ImageCodeInfo 字段
     */
    fun getFields(): SVMHeapScanner.ImageCodeInfoFields? = fields

    /**
     * 获取原始入口点数据（包含 sourceClassIndex 和 sourceMethodNameIndex）
     */
    fun getEntryPoints(): List<SVMCodeInfoDecoder.MethodEntryPoint> = entryPoints

    /**
     * 获取代码段的起始地址
     */
    private fun getCodeStartAddr(): Long {
        if (binaryFile.svmCodeSection != 0L) {
            return when (binaryFile.binType) {
                Constants.BinType.MACHO -> binaryFile.svmCodeSection + 0x100000000L
                Constants.BinType.ELF -> binaryFile.svmCodeSection
                Constants.BinType.PE -> binaryFile.svmCodeSection
                else -> 0L
            }
        }

        // 回退：使用二进制类型对应的默认代码起始地址
        // 注意：不能调用 binaryFile.getJavaMainAddr()，否则会触发循环依赖
        //   getJavaMainAddr() → getMethod() → getSvmMethodName() → initSvmMapping() → build() → getCodeStartAddr()
        return when (binaryFile.binType) {
            Constants.BinType.MACHO -> 0x100004000L
            Constants.BinType.ELF -> 0x4a000L
            Constants.BinType.PE -> 0x1000L
            else -> 0L
        }
    }

    /**
     * 判断是否有可用的方法映射
     */
    fun isAvailable(): Boolean {
        if (!built) build()
        return methodMap.isNotEmpty()
    }

    /**
     * 获取指定地址范围内所有 IP 的内联调用栈。
     *
     * 返回 TreeMap<Long, List<ResolvedInlineFrame>>，其中：
     * - key 是绝对地址
     * - value 是内联帧列表（从最内层到最外层）
     *
     * 只包含有实际内联的 IP（栈深度 > 1）。
     *
     * @param startAddr 起始地址（包含）
     * @param endAddr 结束地址（不包含）
     * @return IP → 内联栈 的映射
     */
    fun getInlineStacksForRange(startAddr: Long, endAddr: Long): TreeMap<Long, List<ResolvedInlineFrame>> {
        if (!built) build()

        val result = TreeMap<Long, List<ResolvedInlineFrame>>()
        val dec = decoder ?: return result
        val flds = fields ?: return result

        // 二分查找范围内的 IP 条目
        for (entry in ipEntriesInRange(startAddr, endAddr)) {

            val rawStack = dec.decodeCompressedInlineStack(entry.frameInfoIndex) ?: continue

            // 解析原始索引为类名和方法名
            val resolved = rawStack.mapNotNull { frame ->
                val className = if (frame.sourceClassIndex in flds.classNames.indices) {
                    flds.classNames[frame.sourceClassIndex]
                } else return@mapNotNull null

                val methodName = if (frame.sourceMethodNameIndex in flds.memberNames.indices) {
                    flds.memberNames[frame.sourceMethodNameIndex]
                } else return@mapNotNull null

                if (className.isBlank() || methodName.isBlank()) return@mapNotNull null

                ResolvedInlineFrame(className, methodName, frame.sourceLineNumber, frame.encodedBci)
            }

            if (resolved.size > 1) {
                // 只存储有实际内联的 IP（栈深度 > 1）
                result[entry.absoluteAddress] = resolved
            }
        }

        return result
    }

    /**
     * 获取方法地址范围内所有 IP 的内联上下文（包含非内联条目）。
     *
     * 与 getInlineStacksForRange 不同，此方法也包含栈深度 == 1 的 IP,
     * 用于在 floorEntry 查找时正确标识内联区域的边界。
     *
     * - 栈深度 > 1: IP 处于某个内联方法内部（帧列表从最内层到最外层）
     * - 栈深度 == 1: IP 处于宿主方法本身（非内联），用作边界标记
     *
     * @param startAddr 起始地址（包含）
     * @param endAddr 结束地址（不包含）
     * @return IP → 内联上下文 的完整映射
     */
    fun getAllInlineContextsForRange(startAddr: Long, endAddr: Long): TreeMap<Long, List<ResolvedInlineFrame>> {
        if (!built) build()

        val result = TreeMap<Long, List<ResolvedInlineFrame>>()
        val dec = decoder ?: return result
        val flds = fields ?: return result

        for (entry in ipEntriesInRange(startAddr, endAddr)) {

            val rawStack = dec.decodeCompressedInlineStack(entry.frameInfoIndex)

            if (rawStack != null) {
                val resolved = rawStack.mapNotNull { frame ->
                    val className = if (frame.sourceClassIndex in flds.classNames.indices) {
                        flds.classNames[frame.sourceClassIndex]
                    } else return@mapNotNull null

                    val methodName = if (frame.sourceMethodNameIndex in flds.memberNames.indices) {
                        flds.memberNames[frame.sourceMethodNameIndex]
                    } else return@mapNotNull null

                    if (className.isBlank() || methodName.isBlank()) return@mapNotNull null

                    ResolvedInlineFrame(className, methodName, frame.sourceLineNumber, frame.encodedBci)
                }

                if (resolved.isNotEmpty()) {
                    result[entry.absoluteAddress] = resolved
                }
            }
        }

        return result
    }

    /**
     * 获取指定地址的内联调用栈（精确匹配）。
     *
     * @param addr 绝对地址
     * @return 内联帧列表（从最内层到最外层），或 null
     */
    fun getInlineStack(addr: Long): List<ResolvedInlineFrame>? {
        if (!built) build()

        val dec = decoder ?: return null
        val flds = fields ?: return null

        // 在 ipEntryByAddress 中 O(1) 查找精确匹配
        val entry = ipEntryByAddress[addr] ?: return null
        val rawStack = dec.decodeCompressedInlineStack(entry.frameInfoIndex) ?: return null

        return rawStack.mapNotNull { frame ->
            val className = if (frame.sourceClassIndex in flds.classNames.indices) {
                flds.classNames[frame.sourceClassIndex]
            } else return@mapNotNull null

            val methodName = if (frame.sourceMethodNameIndex in flds.memberNames.indices) {
                flds.memberNames[frame.sourceMethodNameIndex]
            } else return@mapNotNull null

            if (className.isBlank() || methodName.isBlank()) return@mapNotNull null

            ResolvedInlineFrame(className, methodName, frame.sourceLineNumber, frame.encodedBci)
        }.ifEmpty { null }
    }

    /**
     * 获取所有 IP 条目
     */
    fun getAllIPEntries(): List<SVMCodeInfoDecoder.IPEntry> = allIPEntries

    private var referenceMapEncoding: ByteArray = ByteArray(0)
    private val ipEntryByAddress by lazy { allIPEntries.associateBy { it.absoluteAddress } }

    /**
     * 恰在 ip 处(调用的返回地址)记录的栈上引用：各引用的栈偏移(相对调用时的 sp)与是否压缩。
     * 没有这个 IP 条目或没有引用表时为 null；空表为空列表。
     */
    fun stackObjectReferencesAt(ip: Long): List<Pair<Long, Boolean>>? {
        val e = ipEntryByAddress[ip] ?: return null
        if (e.referenceMapIndex == -1L || referenceMapEncoding.isEmpty()) return null
        return decoder?.stackObjectReferences(referenceMapEncoding, e.referenceMapIndex)
    }

    fun stackReferencesAt(ip: Long): List<Pair<Long, Boolean>>? {
        val e = ipEntryByAddress[ip] ?: return null
        if (e.referenceMapIndex == -1L || referenceMapEncoding.isEmpty()) return null
        return decoder?.stackReferences(referenceMapEncoding, e.referenceMapIndex)
    }

    fun getCodeInfoFields(): SVMHeapScanner.ImageCodeInfoFields? = fields

    /**
     * Proves forwarding targets of devirtualized/inlined `$$Lambda$` / `$$Lambda/` SAM methods from the binary's
     * compressed inline stacks and direct call instructions at inlined lambda IPs:
     *   (lambdaClass, samMethodName) -> Set of (targetClass, targetMethodName).
     */
    private val inlinedLambdaTargetsCache: Map<Pair<String, String>, Set<Pair<String, String>>> by lazy {
        if (!built) build()
        val dec = decoder ?: return@lazy emptyMap()
        val flds = fields ?: return@lazy emptyMap()
        val isLambdaClassIdx = BooleanArray(flds.classNames.size) {
            io.vlinx.image.analyzer.core.LambdaNames.isLambda(flds.classNames[it])
        }
        if (isLambdaClassIdx.none { it }) return@lazy emptyMap()
        val result = HashMap<Pair<String, String>, LinkedHashSet<Pair<String, String>>>()
        val isAarch64 = binaryFile.getArch() == "aarch64"
        for (entry in allIPEntries) {
            val rawStack = dec.decodeCompressedInlineStack(entry.frameInfoIndex) ?: continue
            if (rawStack.size <= 1) continue
            for (i in rawStack.indices) {
                val frame = rawStack[i]
                val ci = frame.sourceClassIndex
                if (ci !in isLambdaClassIdx.indices || !isLambdaClassIdx[ci]) continue
                val mi = frame.sourceMethodNameIndex
                if (mi !in flds.memberNames.indices) continue
                val lamCls = flds.classNames[ci]
                val lamMethod = flds.memberNames[mi]
                if (lamMethod.isBlank()) continue
                if (i > 0) {
                    val inner = rawStack[i - 1]
                    val ici = inner.sourceClassIndex
                    val imi = inner.sourceMethodNameIndex
                    if (ici in flds.classNames.indices && imi in flds.memberNames.indices) {
                        val tCls = flds.classNames[ici]
                        val tMethod = flds.memberNames[imi]
                        if (tCls.isNotBlank() && tMethod.isNotBlank() && tCls != lamCls) {
                            result.getOrPut(lamCls to lamMethod) { LinkedHashSet() }.add(tCls to tMethod)
                        }
                    }
                } else {
                    val callee = directCallTargetBefore(entry.absoluteAddress, isAarch64)
                    if (callee != null && callee.className != lamCls) {
                        result.getOrPut(lamCls to lamMethod) { LinkedHashSet() }.add(callee.className to callee.methodName)
                    }
                }
            }
        }
        result
    }

    private fun directCallTargetBefore(returnIp: Long, isAarch64: Boolean): MethodInfo? {
        val memAddr = if (binaryFile.binType == Constants.BinType.MACHO && returnIp >= 0x100000000L) {
            returnIp - 0x100000000L
        } else returnIp
        val target = if (isAarch64) {
            val bytes = runCatching { binaryFile.readMemory(memAddr - 4, 4) }.getOrNull() ?: return null
            if (bytes.size != 4) return null
            val insn = java.nio.ByteBuffer.wrap(bytes).order(java.nio.ByteOrder.LITTLE_ENDIAN).int
            if ((insn ushr 26) != 0x25) return null
            val imm26 = (insn shl 6) shr 6
            (returnIp - 4) + (imm26.toLong() shl 2)
        } else {
            val bytes = runCatching { binaryFile.readMemory(memAddr - 5, 5) }.getOrNull() ?: return null
            if (bytes.size != 5 || bytes[0] != 0xE8.toByte()) return null
            val rel32 = java.nio.ByteBuffer.wrap(bytes, 1, 4).order(java.nio.ByteOrder.LITTLE_ENDIAN).int
            returnIp + rel32.toLong()
        }
        val info = getMethodInfo(target) ?: return null
        return info.takeIf { it.address == target }
    }

    private val inlinedLambdaInnerCallsCache: Map<Pair<String, String>, Set<Pair<String, String>>> by lazy {
        if (!built) build()
        val dec = decoder ?: return@lazy emptyMap()
        val flds = fields ?: return@lazy emptyMap()
        val isLambdaClassIdx = BooleanArray(flds.classNames.size) {
            io.vlinx.image.analyzer.core.LambdaNames.isLambda(flds.classNames[it])
        }
        if (isLambdaClassIdx.none { it }) return@lazy emptyMap()
        val result = HashMap<Pair<String, String>, LinkedHashSet<Pair<String, String>>>()
        for (entry in allIPEntries) {
            val rawStack = dec.decodeCompressedInlineStack(entry.frameInfoIndex) ?: continue
            if (rawStack.size <= 2) continue
            for (i in 2 until rawStack.size) {
                val frame = rawStack[i]
                val ci = frame.sourceClassIndex
                if (ci !in isLambdaClassIdx.indices || !isLambdaClassIdx[ci]) continue
                val mi = frame.sourceMethodNameIndex
                if (mi !in flds.memberNames.indices) continue
                val lamCls = flds.classNames[ci]
                val lamMethod = flds.memberNames[mi]
                if (lamMethod.isBlank()) continue
                val host = io.vlinx.image.analyzer.core.LambdaNames.hostOf(lamCls)
                val mid = rawStack[i - 1]
                val mci = mid.sourceClassIndex
                val mmi = mid.sourceMethodNameIndex
                if (mci !in flds.classNames.indices || mmi !in flds.memberNames.indices) continue
                if (flds.classNames[mci] != host || !flds.memberNames[mmi].startsWith("lambda\$")) continue
                val inner = rawStack[i - 2]
                val ici = inner.sourceClassIndex
                val imi = inner.sourceMethodNameIndex
                if (ici !in flds.classNames.indices || imi !in flds.memberNames.indices) continue
                val tCls = flds.classNames[ici]
                val tMethod = flds.memberNames[imi]
                if (tCls.isNotBlank() && tMethod.isNotBlank() && tCls != lamCls) {
                    result.getOrPut(lamCls to lamMethod) { LinkedHashSet() }.add(tCls to tMethod)
                }
            }
        }
        result
    }

    fun inlinedLambdaTargets(lambdaClass: String, samMethodName: String): Set<Pair<String, String>> =
        inlinedLambdaTargetsCache[lambdaClass to samMethodName].orEmpty()

    fun inlinedLambdaInnerCalls(lambdaClass: String, samMethodName: String): Set<Pair<String, String>> =
        inlinedLambdaInnerCallsCache[lambdaClass to samMethodName].orEmpty()
}
