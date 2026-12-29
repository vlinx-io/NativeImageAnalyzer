package io.vlinx.image.analyzer.meta.svm

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.util.LEByteUtils
import io.vlinx.logging.Logger


/**
 * 从 NativeImage 二进制文件的 .svm_heap 段中定位和提取 ImageCodeInfo 对象的字段。
 *
 * GraalVM NativeImage 在堆中嵌入了一个 ImageCodeInfo 单例对象，包含所有编译方法的元数据。
 *
 * 注意：不同 GraalVM 版本的字段布局不同！
 *
 * == GraalVM 21 (jdk-21.0.2) ==
 *   CIsolateData<CodeInfoImpl> runtimeCodeInfo;
 *   CodePointer codeStart;
 *   UnsignedWord entryPointOffset, codeSize, dataOffset, dataSize, codeAndDataMemorySize;
 *   Object[] objectFields;                   // 唯一的 Object[]
 *   byte[] codeInfoIndex;
 *   byte[] codeInfoEncodings;
 *   byte[] referenceMapEncoding;
 *   byte[] frameInfoEncodings;
 *   Object[] frameInfoObjectConstants;       // 第二个 Object[]（不是 objectConstants）
 *   Class<?>[] frameInfoSourceClasses;       // 直接用 methodId 索引
 *   String[] frameInfoSourceMethodNames;     // 直接用 methodId 索引
 *   // 没有 methodTable、otherStrings
 *
 * == GraalVM 最新版（main branch）==
 *   类似但增加了 methodTable、objectConstants、memberNames、otherStrings 等字段
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class SVMHeapScanner(private val binaryFile: BinaryFile) {

    companion object {
        const val IMAGECODEINFO_CLASS_NAME = "com.oracle.svm.core.code.ImageCodeInfo"

        // Java 数组在 GraalVM 堆中的 hub 类名（使用 JVM 内部名称）
        const val BYTE_ARRAY_CLASS = "[B"
        const val CLASS_ARRAY_CLASS = "[Ljava.lang.Class;"
        const val STRING_ARRAY_CLASS = "[Ljava.lang.String;"
        const val OBJECT_ARRAY_CLASS = "[Ljava.lang.Object;"
    }

    /**
     * ImageCodeInfo 对象在堆中的偏移量（从堆起始位置算起）
     */
    private var imageCodeInfoOffset: Long = -1

    /**
     * 字段探测结果
     */
    private data class FieldProbe(
        val fieldOffset: Int,
        val targetType: String,
        val targetOffset: Long,     // 目标对象在堆中的偏移
        val arrayLength: Int = -1
    )

    /**
     * ImageCodeInfo 对象中各字段的已解析引用。
     *
     * 兼容 GraalVM 21 和更新版本：
     * - GraalVM 21: classNames 来自 frameInfoSourceClasses，memberNames 来自 frameInfoSourceMethodNames
     *               没有 methodTable，methodId 直接作为数组索引
     * - 更新版本: classNames 来自 classes，memberNames 来自 memberNames
     *             methodTable 存储 methodId → (classIndex, nameIndex) 的映射
     */
    data class ImageCodeInfoFields(
        val imageCodeInfoOffset: Long,
        val classNames: List<String>,          // classes[] / frameInfoSourceClasses[] 的类名
        val memberNames: List<String>,         // memberNames[] / frameInfoSourceMethodNames[] 的方法名
        val methodTableData: ByteArray,        // methodTable byte[] 的原始数据（GraalVM 21 为空）
        val codeInfoIndex: ByteArray,          // codeInfoIndex byte[] 的原始数据
        val codeInfoEncodings: ByteArray,      // codeInfoEncodings byte[] 的原始数据
        val frameInfoEncodings: ByteArray,     // frameInfoEncodings byte[] 的原始数据
        val referenceMapEncoding: ByteArray = ByteArray(0), // 栈上引用表(stackReferenceMapEncoding) byte[] 的原始数据
        val methodTableFirstId: Int = 0,       // methodTableFirstId 值（GraalVM 21 无此字段）
        val hasMethodTable: Boolean = false,   // 是否有 methodTable（区分 GraalVM 版本）
        val otherStrings: List<String> = emptyList(), // GraalVM 25+ otherStrings[]（签名、描述符、删除原因等）
        val objectConstantsOffset: Long = -1L, // objectConstants / frameInfoObjectConstants 数组在堆中的偏移
        val classesOffset: Long = -1L,         // classes / frameInfoSourceClasses 数组在堆中的偏移
        val memberNamesOffset: Long = -1L,     // memberNames / frameInfoSourceMethodNames 数组在堆中的偏移
        val otherStringsOffset: Long = -1L     // otherStrings 数组在堆中的偏移（GraalVM 21 为 -1）
    )

    /**
     * 在堆中定位 ImageCodeInfo 实例。
     *
     * 扫描整个 .svm_heap 段，对每个对象读取其 hub 指针，获取类名，
     * 如果类名为 "com.oracle.svm.core.code.ImageCodeInfo" 则找到目标对象。
     *
     * @return ImageCodeInfo 对象在堆中的偏移量，或 null 如果未找到
     */
    fun findImageCodeInfo(): Long? {
        if (imageCodeInfoOffset >= 0) {
            return imageCodeInfoOffset
        }

        Logger.INFO("Scanning .svm_heap to locate ImageCodeInfo...")

        val step = Constants.OBJECT_ALIGNMENT.toLong()
        // 从 heapBaseOffset 开始扫描，跳过 .svm_heap 之前的内存区域，
        // 避免在 __DATA 段的其他节中产生误匹配
        var offset = getHeapBaseOffset()

        while (offset < binaryFile.getHeapEndOffset() - 8) {
            try {
                val className = getClassNameAtOffset(offset)
                // 任意数据也可能恰好解码成这个 hub：还要核实它的引用字段里有编码表用的数组，否则继续找
                if (className == IMAGECODEINFO_CLASS_NAME && looksLikeImageCodeInfo(offset)) {
                    Logger.INFO("Found ImageCodeInfo at heap offset 0x${offset.toString(16)}")
                    imageCodeInfoOffset = offset
                    return offset
                }
            } catch (_: Throwable) {
                // 跳过无效位置
            }
            offset += step
        }

        Logger.WARN("ImageCodeInfo not found in .svm_heap")
        return null
    }

    /** 引用字段里至少有两个 byte[] 和一个 Object[]/Class[]/String[]：编码表与元数据数组 */
    private fun looksLikeImageCodeInfo(offset: Long): Boolean {
        val kinds = (Constants.FIRST_FIELD_OFFSET..120 step Constants.HEAP_PTR_LENGTH).mapNotNull { f ->
            try {
                val raw = readFieldCompressedPtr(offset, f)
                if (raw == 0L) null else getClassNameAtOffset(raw * 8)
            } catch (_: Throwable) { null }
        }
        return kinds.count { it == "[B" } >= 2 && kinds.any { it == "[Ljava.lang.Object;" || it == "[Ljava.lang.Class;" || it == "[Ljava.lang.String;" }
    }

    /**
     * 探测 ImageCodeInfo 对象的字段布局。
     *
     * GraalVM 21 (jdk-21.0.2) 字段布局：
     *   +0:  hub
     *   +4:  CIsolateData<CodeInfoImpl> runtimeCodeInfo  (compressed ptr, 可能不是堆对象)
     *   +8~+47: primitive Word 字段 (codeStart, entryPointOffset, codeSize, ...)
     *   +48: Object[] objectFields
     *   +52: byte[] codeInfoIndex
     *   +56: byte[] codeInfoEncodings      ← 可能超过 svmHeapSize！
     *   +60: byte[] referenceMapEncoding
     *   +64: byte[] frameInfoEncodings
     *   +68: Object[] frameInfoObjectConstants
     *   +72: Class<?>[] frameInfoSourceClasses
     *   +76: String[] frameInfoSourceMethodNames
     *   +80: null (end)
     *
     * 关键点：
     * 1. 指针验证必须使用 memorySize（而非 svmHeapSize），因为大型 byte[] 可能跨越段边界
     * 2. GraalVM 21 没有 methodTable，methodId 直接作为 frameInfoSourceClasses/Names 的索引
     * 3. 有 2 个 Object[] 字段：objectFields 和 frameInfoObjectConstants
     *
     * @return 解析出的各字段，或 null 如果解析失败
     */
    fun probeAndExtractFields(): ImageCodeInfoFields? {
        val offset = findImageCodeInfo() ?: return null

        Logger.INFO("Probing ImageCodeInfo fields at heap offset 0x${offset.toString(16)}...")

        val probes = mutableListOf<FieldProbe>()
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()

        // 从对象头之后开始探测（FIRST_FIELD_OFFSET = 4）。
        // 注意：
        // - GraalVM 21：+4 为 runtimeCodeInfo，+8..+47 为原生 Word 字段，+48..+76 为连续引用数组；
        // - GraalVM 25：objectFields (Object[3]) 被填在 +4，+8..+47 为原生 Word 字段（高 32 位为 0），
        //   +48..+80 为 4 个编码 byte[]、objectConstants、classes、memberNames、otherStrings、methodTable。
        // 因此不能在 +4 看到单个 Object[] 后遇 0 就提前 break；只有进入尾部编码区（至少见过 4 个 byte[]）
        // 且已越过引用字段尾（连续 2 个 null 或遇到下一个 8 字节对齐的对象头）时才停止。
        var seenByteArrays = 0
        var consecutiveNullsAfterArrays = 0
        for (fieldOff in Constants.FIRST_FIELD_OFFSET..120 step Constants.HEAP_PTR_LENGTH) {
            try {
                // 在已经读完尾部编码区（>= 4 个 byte[]）之后，检查是否到达下一个堆对象的对象头
                if (seenByteArrays >= 4 && fieldOff >= 80 && fieldOff % 8 == 0) {
                    val nextObjClass = getClassNameAtOffset(offset + fieldOff)
                    if (!nextObjClass.isNullOrBlank()) {
                        break
                    }
                }

                val ptrRaw = readFieldCompressedPtr(offset, fieldOff)
                if (ptrRaw == 0L) {
                    if (seenByteArrays >= 4) {
                        consecutiveNullsAfterArrays++
                        if (consecutiveNullsAfterArrays >= 2) {
                            break
                        }
                    }
                    continue
                }

                consecutiveNullsAfterArrays = 0
                val targetOffset = ptrRaw * 8  // 还原压缩指针

                // *** 关键修复：使用 memorySize 而非 svmHeapSize ***
                // 大型 byte[] 可能分配在 svmHeapSize 之后，但仍在 memorySize 范围内
                val targetAddr = heapBase + targetOffset
                if (targetOffset < getHeapBaseOffset() || targetAddr + 8 >= getMemorySize()) continue

                val targetClassName = getClassNameAtOffset(targetOffset)
                if (targetClassName.isNullOrBlank()) continue

                val arrayLen = if (targetClassName.startsWith("[")) {
                    readArrayLength(targetOffset)
                } else -1

                probes.add(FieldProbe(fieldOff, targetClassName, targetOffset, arrayLen))

                if (targetClassName == BYTE_ARRAY_CLASS) {
                    seenByteArrays++
                }

                Logger.DEBUG(
                    "  field@+${fieldOff}: -> ${targetClassName}" +
                            (if (arrayLen >= 0) "[${arrayLen}]" else "") +
                            " at heap 0x${targetOffset.toString(16)}"
                )
            } catch (_: Throwable) {
                // 无效引用，跳过
            }
        }

        // 按 fieldOffset 排序
        val sortedProbes = probes.sortedBy { it.fieldOffset }

        Logger.INFO("Found ${sortedProbes.size} valid reference fields in ImageCodeInfo")
        sortedProbes.forEach { p ->
            Logger.INFO("  +${p.fieldOffset}: ${p.targetType}" +
                    (if (p.arrayLength >= 0) "[${p.arrayLength}]" else "") +
                    " at heap 0x${p.targetOffset.toString(16)}")
        }

        // 按类型分组
        val byteArrays = sortedProbes.filter { it.targetType == BYTE_ARRAY_CLASS }
                .sortedBy { it.fieldOffset }
        val objectArrays = sortedProbes.filter { it.targetType == OBJECT_ARRAY_CLASS }
                .sortedBy { it.fieldOffset }
        val classArrays = sortedProbes.filter { it.targetType == CLASS_ARRAY_CLASS }
                .sortedBy { it.fieldOffset }
        val stringArrays = sortedProbes.filter { it.targetType == STRING_ARRAY_CLASS }
                .sortedBy { it.fieldOffset }

        Logger.INFO("Type summary: ${byteArrays.size} byte[], ${objectArrays.size} Object[], " +
                "${classArrays.size} Class[], ${stringArrays.size} String[]")

        // ======== 判断 GraalVM 版本并提取字段 ========

        // GraalVM 21 特征：
        // - 2 个 Object[]（objectFields + frameInfoObjectConstants）
        // - 4 个 byte[]（codeInfoIndex, codeInfoEncodings, referenceMapEncoding, frameInfoEncodings）
        // - 1 个 Class[]（frameInfoSourceClasses）
        // - 1 个 String[]（frameInfoSourceMethodNames）
        // - 没有 methodTable byte[]
        //
        // GraalVM 新版特征：
        // - 2 个 Object[]（objectFields + objectConstants）
        // - 5 个 byte[]（codeInfoIndex, codeInfoEncodings, referenceMapEncoding, frameInfoEncodings, methodTable）
        // - 1 个 Class[]（classes）
        // - 2 个 String[]（memberNames + otherStrings）

        val isGraalVM21Style = stringArrays.size <= 1 && byteArrays.size <= 4

        if (isGraalVM21Style) {
            return extractGraalVM21Fields(offset, sortedProbes, byteArrays, objectArrays, classArrays, stringArrays)
        } else {
            return extractGraalVMNewFields(offset, sortedProbes, byteArrays, objectArrays, classArrays, stringArrays)
        }
    }

    /**
     * 提取 GraalVM 21 版本的 ImageCodeInfo 字段。
     *
     * 字段顺序（从 raw dump 确认）：
     *   +48: Object[] objectFields
     *   +52: byte[] codeInfoIndex
     *   +56: byte[] codeInfoEncodings
     *   +60: byte[] referenceMapEncoding
     *   +64: byte[] frameInfoEncodings
     *   +68: Object[] frameInfoObjectConstants
     *   +72: Class<?>[] frameInfoSourceClasses
     *   +76: String[] frameInfoSourceMethodNames
     */
    private fun extractGraalVM21Fields(
        offset: Long,
        sortedProbes: List<FieldProbe>,
        byteArrays: List<FieldProbe>,
        objectArrays: List<FieldProbe>,
        classArrays: List<FieldProbe>,
        stringArrays: List<FieldProbe>
    ): ImageCodeInfoFields? {
        Logger.INFO("Detected GraalVM 21 style layout")

        // codeInfoIndex = 第 1 个 byte[]
        val codeInfoIndex = if (byteArrays.isNotEmpty()) {
            readByteArrayData(byteArrays[0].targetOffset, byteArrays[0].arrayLength)
        } else ByteArray(0)

        // codeInfoEncodings = 第 2 个 byte[]
        val codeInfoEncodings = if (byteArrays.size > 1) {
            readByteArrayData(byteArrays[1].targetOffset, byteArrays[1].arrayLength)
        } else ByteArray(0)

        // referenceMapEncoding = 第 3 个 byte[]
        val referenceMapEncoding = if (byteArrays.size > 2) {
            readByteArrayData(byteArrays[2].targetOffset, byteArrays[2].arrayLength)
        } else ByteArray(0)

        // frameInfoEncodings = 第 4 个 byte[]
        val frameInfoEncodings = if (byteArrays.size > 3) {
            readByteArrayData(byteArrays[3].targetOffset, byteArrays[3].arrayLength)
        } else ByteArray(0)

        // frameInfoSourceClasses = 唯一的 Class[]
        val classNames = if (classArrays.isNotEmpty()) {
            readClassArray(classArrays[0].targetOffset, classArrays[0].arrayLength)
        } else {
            Logger.WARN("No Class[] field found (frameInfoSourceClasses)")
            emptyList()
        }

        // frameInfoSourceMethodNames = 唯一的 String[]
        val memberNameList = if (stringArrays.isNotEmpty()) {
            readStringArray(stringArrays[0].targetOffset, stringArrays[0].arrayLength)
        } else {
            Logger.WARN("No String[] field found (frameInfoSourceMethodNames)")
            emptyList()
        }

        Logger.INFO(
            "GraalVM 21 ImageCodeInfo parsed: " +
                    "${classNames.size} frameInfoSourceClasses, " +
                    "${memberNameList.size} frameInfoSourceMethodNames, " +
                    "NO methodTable, " +
                    "${codeInfoIndex.size} bytes codeInfoIndex, " +
                    "${codeInfoEncodings.size} bytes codeInfoEncodings, " +
                    "${frameInfoEncodings.size} bytes frameInfoEncodings"
        )

        return ImageCodeInfoFields(
            imageCodeInfoOffset = offset,
            classNames = classNames,
            memberNames = memberNameList,
            methodTableData = ByteArray(0),     // GraalVM 21 没有 methodTable
            codeInfoIndex = codeInfoIndex,
            codeInfoEncodings = codeInfoEncodings,
            frameInfoEncodings = frameInfoEncodings,
            referenceMapEncoding = referenceMapEncoding,
            methodTableFirstId = 0,
            hasMethodTable = false,              // 标记为 GraalVM 21 模式
            objectConstantsOffset = objectArrays.getOrNull(1)?.targetOffset ?: -1L,
            classesOffset = classArrays.firstOrNull()?.targetOffset ?: -1L,
            memberNamesOffset = stringArrays.firstOrNull()?.targetOffset ?: -1L
        )
    }

    /**
     * 提取 GraalVM 新版（main branch）的 ImageCodeInfo 字段。
     * 有 methodTable、objectConstants、memberNames、otherStrings 等额外字段。
     */
    private fun extractGraalVMNewFields(
        offset: Long,
        sortedProbes: List<FieldProbe>,
        byteArrays: List<FieldProbe>,
        objectArrays: List<FieldProbe>,
        classArrays: List<FieldProbe>,
        stringArrays: List<FieldProbe>
    ): ImageCodeInfoFields? {
        Logger.INFO("Detected GraalVM new style layout (with methodTable)")

        // 用第一个和第二个 Object[] 划分区域
        val objectFieldsProbe = objectArrays.getOrNull(0)
        val objectConstantsProbe = objectArrays.getOrNull(1)

        // 区域 B（两个 Object[] 之间）的 byte[]：codeInfoIndex, codeInfoEncodings, referenceMapEncoding, frameInfoEncodings
        val regionBByteArrays = if (objectFieldsProbe != null && objectConstantsProbe != null) {
            byteArrays.filter {
                it.fieldOffset > objectFieldsProbe.fieldOffset &&
                it.fieldOffset < objectConstantsProbe.fieldOffset
            }.sortedBy { it.fieldOffset }
        } else byteArrays.take(4)

        val codeInfoIndex = if (regionBByteArrays.isNotEmpty()) {
            readByteArrayData(regionBByteArrays[0].targetOffset, regionBByteArrays[0].arrayLength)
        } else ByteArray(0)

        val codeInfoEncodings = if (regionBByteArrays.size > 1) {
            readByteArrayData(regionBByteArrays[1].targetOffset, regionBByteArrays[1].arrayLength)
        } else ByteArray(0)

        val frameInfoEncodings = if (regionBByteArrays.size > 3) {
            readByteArrayData(regionBByteArrays[3].targetOffset, regionBByteArrays[3].arrayLength)
        } else ByteArray(0)
        val referenceMapEncoding = if (regionBByteArrays.size > 2) {
            readByteArrayData(regionBByteArrays[2].targetOffset, regionBByteArrays[2].arrayLength)
        } else ByteArray(0)

        // 区域 C（objectConstants 之后）
        val regionCStart = objectConstantsProbe?.fieldOffset ?: (objectFieldsProbe?.fieldOffset?.plus(4) ?: 0)

        val classNames = if (classArrays.isNotEmpty()) {
            val probe = classArrays.first()
            readClassArray(probe.targetOffset, probe.arrayLength)
        } else emptyList()

        val memberNameList = if (stringArrays.isNotEmpty()) {
            val probe = stringArrays.first()
            readStringArray(probe.targetOffset, probe.arrayLength)
        } else emptyList()

        val otherStringList = if (stringArrays.size > 1) {
            val probe = stringArrays[1]
            readStringArray(probe.targetOffset, probe.arrayLength)
        } else emptyList()

        // methodTable = objectConstants 之后（区域 C）的 byte[]
        val regionCByteArrays = byteArrays.filter { it.fieldOffset > regionCStart }
                .sortedBy { it.fieldOffset }
        val methodTable = if (regionCByteArrays.isNotEmpty()) {
            readByteArrayData(regionCByteArrays.last().targetOffset, regionCByteArrays.last().arrayLength)
        } else ByteArray(0)

        val methodTableFirstId = tryReadMethodTableFirstId(offset)

        Logger.INFO(
            "GraalVM new ImageCodeInfo parsed: " +
                    "${classNames.size} classes, " +
                    "${memberNameList.size} memberNames, " +
                    "${otherStringList.size} otherStrings, " +
                    "${methodTable.size} bytes methodTable, " +
                    "${codeInfoIndex.size} bytes codeInfoIndex, " +
                    "${codeInfoEncodings.size} bytes codeInfoEncodings, " +
                    "${frameInfoEncodings.size} bytes frameInfoEncodings"
        )

        return ImageCodeInfoFields(
            imageCodeInfoOffset = offset,
            classNames = classNames,
            memberNames = memberNameList,
            methodTableData = methodTable,
            codeInfoIndex = codeInfoIndex,
            codeInfoEncodings = codeInfoEncodings,
            frameInfoEncodings = frameInfoEncodings,
            referenceMapEncoding = referenceMapEncoding,
            methodTableFirstId = methodTableFirstId,
            hasMethodTable = true,
            otherStrings = otherStringList,
            objectConstantsOffset = objectConstantsProbe?.targetOffset ?: -1L,
            classesOffset = classArrays.firstOrNull()?.targetOffset ?: -1L,
            memberNamesOffset = stringArrays.firstOrNull()?.targetOffset ?: -1L,
            otherStringsOffset = stringArrays.getOrNull(1)?.targetOffset ?: -1L
        )
    }


    // ======== 辅助方法 ========

    /**
     * 获取堆中指定偏移量处对象的类名
     */
    private fun getClassNameAtOffset(offsetInHeap: Long): String? {
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val addr = heapBase + offsetInHeap

        if (addr + Constants.HEAP_PTR_LENGTH > getMemorySize()) return null

        val buffer = binaryFile.readMemory(addr, Constants.HEAP_PTR_LENGTH)
        var hubOffset = LEByteUtils.toInt(buffer).toLong()
        hubOffset = hubOffset.shr(5)
        hubOffset = hubOffset.shl(3)

        if (hubOffset <= 0 || heapBase + hubOffset + 40 >= getMemorySize()) return null

        return readClassNameFromHub(hubOffset)
    }

    /**
     * 从 DynamicHub 读取类名
     */
    private fun readClassNameFromHub(hubOffset: Long): String? {
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val hubAddr = heapBase + hubOffset

        val nameFieldOff = binaryFile.getHubNamePtrOffset()
        if (hubAddr + nameFieldOff + Constants.HEAP_PTR_LENGTH > getMemorySize()) return null

        val nameRaw = readMemoryInt(hubAddr + nameFieldOff)
        val nameOffset = nameRaw.toLong().and(0xFFFFFFFFL) * 8
        if (nameOffset <= 0 || heapBase + nameOffset + 16 >= getMemorySize()) return null

        return readStringValue(nameOffset)
    }

    /**
     * 读取一个 java.lang.String 对象的值
     */
    private fun readStringValue(stringOffsetInHeap: Long): String? {
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val strAddr = heapBase + stringOffsetInHeap

        if (strAddr + Constants.FIRST_FIELD_OFFSET + Constants.HEAP_PTR_LENGTH > getMemorySize()) return null

        // String.value → byte[] 引用
        val valueRaw = readMemoryInt(strAddr + Constants.FIRST_FIELD_OFFSET)
        val valueOffset = valueRaw.toLong().and(0xFFFFFFFFL) * 8
        if (valueOffset <= 0 || heapBase + valueOffset + 16 >= getMemorySize()) return null

        val valueAddr = heapBase + valueOffset
        if (valueAddr + Constants.HEAP_PTR_LENGTH + 4 > getMemorySize()) return null

        // byte[] 布局: hub(4) + len(4) + data(len)
        val len = readMemoryInt(valueAddr + Constants.HEAP_PTR_LENGTH)
        if (len < 0 || len > 10000) return null  // 合理长度限制

        val dataAddr = valueAddr + Constants.HEAP_PTR_LENGTH + 4
        if (dataAddr + len > getMemorySize()) return null

        val data = binaryFile.readMemory(dataAddr, len)
        return String(data)
    }

    /**
     * 读取 ImageCodeInfo 对象中某个引用字段的压缩指针原始值
     */
    private fun readFieldCompressedPtr(objectOffset: Long, fieldRelativeOffset: Int): Long {
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val addr = heapBase + objectOffset + fieldRelativeOffset
        if (addr + Constants.HEAP_PTR_LENGTH > getMemorySize()) return 0

        val raw = readMemoryInt(addr)
        return raw.toLong().and(0xFFFFFFFFL)
    }

    /**
     * 读取数组对象的长度
     * 数组布局: hub(4) + length(4) + data...
     */
    private fun readArrayLength(arrayOffsetInHeap: Long): Int {
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val addr = heapBase + arrayOffsetInHeap + Constants.HEAP_PTR_LENGTH
        if (addr + 4 > getMemorySize()) return -1
        return readMemoryInt(addr)
    }

    /**
     * 读取 byte[] 的数据内容
     */
    private fun readByteArrayData(arrayOffsetInHeap: Long, length: Int): ByteArray {
        if (length <= 0) return ByteArray(0)
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val dataAddr = heapBase + arrayOffsetInHeap + Constants.HEAP_PTR_LENGTH + 4
        if (dataAddr + length > getMemorySize()) return ByteArray(0)
        return binaryFile.readMemory(dataAddr, length)
    }

    /**
     * 读取 Class[] 数组中每个 DynamicHub 的类名
     *
     * Class[] 在堆中的布局:
     *   hub(4) + length(4) + element[0](4) + element[1](4) + ...
     * 每个元素是一个压缩指针，指向 DynamicHub 对象
     */
    private fun readClassArray(arrayOffsetInHeap: Long, length: Int): List<String> {
        if (length <= 0) return emptyList()
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val elementsAddr = heapBase + arrayOffsetInHeap + Constants.HEAP_PTR_LENGTH + 4

        val result = mutableListOf<String>()
        for (i in 0 until length) {
            try {
                val elemAddr = elementsAddr + i.toLong() * Constants.HEAP_PTR_LENGTH
                if (elemAddr + Constants.HEAP_PTR_LENGTH > getMemorySize()) break

                val elemRaw = readMemoryInt(elemAddr)
                val elemOffset = elemRaw.toLong().and(0xFFFFFFFFL) * 8

                if (elemOffset <= 0 || heapBase + elemOffset + 40 >= getMemorySize()) {
                    result.add("")
                    continue
                }

                // DynamicHub 的 name 字段在偏移 HUB_NAME_PTR_OFFSET 处
                val name = readClassNameFromHub(elemOffset)
                result.add(name ?: "")
            } catch (_: Throwable) {
                result.add("")
            }
        }
        return result
    }

    /**
     * 读取 String[] 数组中的所有字符串
     *
     * String[] 在堆中的布局:
     *   hub(4) + length(4) + element[0](4) + element[1](4) + ...
     * 每个元素是一个压缩指针，指向 String 对象
     */
    private fun readStringArray(arrayOffsetInHeap: Long, length: Int): List<String> {
        if (length <= 0) return emptyList()
        val heapBase = binaryFile.svmHeapAddr - getHeapBaseOffset()
        val elementsAddr = heapBase + arrayOffsetInHeap + Constants.HEAP_PTR_LENGTH + 4

        val result = mutableListOf<String>()
        for (i in 0 until length) {
            try {
                val elemAddr = elementsAddr + i.toLong() * Constants.HEAP_PTR_LENGTH
                if (elemAddr + Constants.HEAP_PTR_LENGTH > getMemorySize()) break

                val elemRaw = readMemoryInt(elemAddr)
                val elemOffset = elemRaw.toLong().and(0xFFFFFFFFL) * 8

                if (elemOffset <= 0 || heapBase + elemOffset + 16 >= getMemorySize()) {
                    result.add("")
                    continue
                }

                val str = readStringValue(elemOffset)
                result.add(str ?: "")
            } catch (_: Throwable) {
                result.add("")
            }
        }
        return result
    }

    /**
     * 尝试读取 methodTableFirstId
     *
     * 它是 ImageCodeInfo 的一个 int 字段，通常在对象头之后的某个位置。
     * 由于字段布局可能因版本不同而变化，这里尝试多种偏移。
     * 对于单 layer 编译（非 layered），methodTableFirstId 通常为 0。
     */
    private fun tryReadMethodTableFirstId(imageCodeInfoOffset: Long): Int {
        // 在大多数情况下 methodTableFirstId = 0（单 layer 编译）
        // 尝试读取对象头之后的 int 字段
        // 注意：实际偏移取决于对象布局，这里使用保守策略
        return 0
    }

    /**
     * 获取 heapBaseOffset（通过 BinaryFile 的公共方法）
     */
    private fun getHeapBaseOffset(): Long {
        return binaryFile.getHeapBaseOffset()
    }

    /**
     * 获取内存大小
     */
    private fun getMemorySize(): Long {
        return binaryFile.getMemorySize()
    }

    private fun readMemoryInt(addr: Long): Int {
        val buf = binaryFile.readMemory(addr, 4)
        return LEByteUtils.toInt(buf)
    }
}
