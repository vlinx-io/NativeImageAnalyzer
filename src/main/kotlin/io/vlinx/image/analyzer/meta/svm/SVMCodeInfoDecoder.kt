package io.vlinx.image.analyzer.meta.svm

import io.vlinx.logging.Logger


/**
 * 解码 GraalVM NativeImage 的 codeInfoEncodings，提取方法入口点。
 *
 * codeInfoEncodings 的编码格式（来自 CodeInfoDecoder.java）：
 *
 * 每个 IP 条目的格式：
 *   [u1 entryFlags]         - 位域编码，指示后续可选字段的存在和大小
 *   [u1 deltaIP]            - 与下一条 IP 的差值（0 = 表尾标记 DELTA_END_OF_TABLE）
 *   [s1|s2|s4 frameSizeEncoding]  - 可选，取决于 FS 标志位
 *   [s1|s2|s4 exceptionOffset]    - 可选，取决于 EX 标志位
 *   [u2|u4 referenceMapIndex]     - 可选，取决于 RM 标志位
 *   [s4 deoptFrameInfoIndex]      - 可选，取决于 FI 标志位
 *
 * entryFlags 位域（来自 GraalVM 21 CodeInfoDecoder.java）：
 *   FS: bits [1:0] - 帧大小编码类型
 *   EX: bits [3:2] - 异常偏移编码类型
 *   RM: bits [5:4] - 引用映射索引编码类型（GraalVM 21: 0=NO_MAP, 1=EMPTY_MAP, 2=U2, 3=U4）
 *   FI: bits [7:6] - 帧信息索引编码类型
 *
 * frameSizeEncoding 中的标志位（GraalVM 21）：
 *   bit 0 (0x1): FRAME_SIZE_METHOD_START（方法起始标志）
 *   bit 1 (0x2): FRAME_SIZE_ENTRY_POINT
 *   bit 2 (0x4): FRAME_SIZE_HAS_CALLEE_SAVED_REGISTERS
 *
 * frameInfoEncodings 的压缩帧格式（GraalVM 21 CompressedFrameInfoEncodingMetadata）：
 *   SVInt sourceClassIndex（如果 < 0，则为共享帧指针）
 *   SVInt encodedSourceMethodNameIndex（如果 < 0，后面还有 uniqueSharedFrameSuccessor）
 *   SVInt encodedSourceLineNumber（如果 < 0，表示帧切片结束）
 *   UV encodedBci
 *   SVInt methodId
 *
 * @see CodeInfoEncoder.encodeIPData
 * @see CodeInfoDecoder.lookupCodeInfo
 * @see FrameInfoDecoder.decodeCompressedFrameData
 * @author vlinx <vlinx@vlinx.io>
 */
class SVMCodeInfoDecoder(
    private val codeInfoIndex: ByteArray,
    private val codeInfoEncodings: ByteArray,
    private val frameInfoEncodings: ByteArray,
    private val codeStartAddr: Long,  // __svm_code_section 的绝对地址
    private val methodTableResolver: ((Int) -> Pair<Int, Int>?)? = null,
    private val methodTableFirstId: Int = 0
) {

    companion object {
        // 来自 CodeInfoDecoder.java (GraalVM 21)

        // 索引粒度默认值
        const val DEFAULT_INDEX_GRANULARITY = 256

        // deltaIP 的表尾标记
        const val DELTA_END_OF_TABLE = 0

        // FS (FrameSize) 标志位
        const val FS_BITS = 2
        const val FS_SHIFT = 0
        const val FS_MASK = (1 shl FS_BITS) - 1
        const val FS_NO_CHANGE = 0
        const val FS_SIZE_S1 = 1
        const val FS_SIZE_S2 = 2
        const val FS_SIZE_S4 = 3

        // EX (ExceptionOffset) 标志位
        const val EX_BITS = 2
        const val EX_SHIFT = FS_SHIFT + FS_BITS  // = 2
        const val EX_MASK = (1 shl EX_BITS) - 1
        const val EX_NO_HANDLER = 0
        const val EX_OFFSET_S1 = 1
        const val EX_OFFSET_S2 = 2
        const val EX_OFFSET_S4 = 3

        // RM (ReferenceMapIndex) 标志位 — GraalVM 21 有 4 个值
        const val RM_BITS = 2
        const val RM_SHIFT = EX_SHIFT + EX_BITS  // = 4
        const val RM_MASK = (1 shl RM_BITS) - 1
        const val RM_NO_MAP = 0
        const val RM_EMPTY_MAP = 1   // GraalVM 21 新增
        const val RM_INDEX_U2 = 2
        const val RM_INDEX_U4 = 3

        // FI (FrameInfo) 标志位
        const val FI_BITS = 2
        const val FI_SHIFT = RM_SHIFT + RM_BITS  // = 6
        const val FI_MASK = (1 shl FI_BITS) - 1
        const val FI_NO_DEOPT = 0
        const val FI_DEOPT_ENTRY_INDEX_S4 = 1
        const val FI_INFO_ONLY_INDEX_S4 = 2
        const val FI_DEFAULT_INFO_INDEX_S4 = 3

        // frameSizeEncoding 中的标志位（GraalVM 21 — 注意：bit 0 = METHOD_START）
        const val FRAME_SIZE_METHOD_START = 0x1   // bit 0
        const val FRAME_SIZE_ENTRY_POINT = 0x2    // bit 1
        const val FRAME_SIZE_STATUS_MASK = 0x7    // bits [2:0]

        // 压缩帧信息常量
        const val UNCOMPRESSED_FRAME_SLICE_MARKER = -1
        const val COMPRESSED_FRAME_POINTER_ADDEND = 2
        const val COMPRESSED_UNIQUE_SUCCESSOR_ADDEND = 1
        const val COMPRESSED_SOURCE_LINE_ADDEND = 3
        const val NO_SUCCESSOR_INDEX = -1

        fun extractFS(entryFlags: Int): Int = (entryFlags shr FS_SHIFT) and FS_MASK
        fun extractEX(entryFlags: Int): Int = (entryFlags shr EX_SHIFT) and EX_MASK
        fun extractRM(entryFlags: Int): Int = (entryFlags shr RM_SHIFT) and RM_MASK
        fun extractFI(entryFlags: Int): Int = (entryFlags shr FI_SHIFT) and FI_MASK

        // Pack200 编码常量（来自 UnsafeArrayTypeWriter.java / AbstractTypeReader.java）
        const val NUM_LOW_CODES = 192   // 字节值 0-191 是终止码（直接值）
        const val NUM_HIGH_CODES = 64   // 字节值 192-255 是延续码
        const val HIGH_WORD_SHIFT = 6   // 延续码每次贡献 6 位数据
        const val MAX_BYTES = 11        // 最多 11 个字节（GraalVM UnsafeArrayTypeWriter）
    }

    /**
     * 方法入口点信息
     */
    data class MethodEntryPoint(
        val relativeIP: Long,           // 相对于代码段起始的偏移
        val absoluteAddress: Long,      // 代码中的绝对地址
        val frameInfoIndex: Int,        // frameInfoEncodings 中的索引
        val sourceClassIndex: Int,      // frameInfoSourceClasses 中的索引
        val sourceMethodNameIndex: Int, // frameInfoSourceMethodNames 中的索引
        val totalFrameSize: Long = -1   // 编译器记录的栈帧总大小(含返回地址)，-1 表示没读到
    ) {
        override fun toString(): String {
            return "MethodEntry(IP=0x${absoluteAddress.toString(16)}, classIdx=$sourceClassIndex, nameIdx=$sourceMethodNameIndex)"
        }
    }

    /**
     * IP 条目信息（包含所有 IP，不仅仅是方法起始点）
     */
    data class IPEntry(
        val relativeIP: Long,           // 相对于代码段起始的偏移
        val absoluteAddress: Long,      // 代码中的绝对地址
        val frameInfoIndex: Int,        // frameInfoEncodings 中的索引
        val isMethodStart: Boolean,     // 是否是方法起始点
        val exceptionOffset: Int = 0,   // 异常处理偏移（有符号，相对于该 IP 的字节偏移，0 = 无处理器）
        /** 栈上引用表在 referenceMapEncoding 中的下标；NO_REFERENCE_MAP 为 -1，空表为 -2 */
        val referenceMapIndex: Long = -1
    )

    /**
     * 栈上引用表：从 referenceMapIndex 起解出各引用所在的栈偏移(相对调用时的 sp)与是否压缩。
     * 格式见 GraalVM CodeReferenceMapDecoder.walkOffsetsFromPointer：一串 (间隔, 个数) 对，UV 编码后再做符号编码，
     * 个数为负表示压缩引用；间隔为负(非首段)表示带派生指针，后跟各派生引用的偏移。(0, 0) 结束。
     */
    fun stackReferences(encoding: ByteArray, index: Long, compressedSize: Int = 4, uncompressedSize: Int = 8): List<Pair<Long, Boolean>>? =
        decodeStackReferences(encoding, index, compressedSize, uncompressedSize, true)

    /** Object bases only: derived interior pointers must never type a Java reference. */
    fun stackObjectReferences(encoding: ByteArray, index: Long, compressedSize: Int = 4, uncompressedSize: Int = 8): List<Pair<Long, Boolean>>? =
        decodeStackReferences(encoding, index, compressedSize, uncompressedSize, false)

    private fun decodeStackReferences(encoding: ByteArray, index: Long, compressedSize: Int, uncompressedSize: Int,
                                     includeDerived: Boolean): List<Pair<Long, Boolean>>? {
        if (index == -2L) return emptyList()
        if (index < 0 || index >= encoding.size) return null
        var idx = index.toInt()
        fun u1(): Long = if (idx < encoding.size) (encoding[idx++].toLong() and 0xff) else throw IndexOutOfBoundsException()
        fun uv(): Long {
            var v = u1()
            if (v >= 192) { var shift = 6L; var i = 2; while (true) { val b = u1(); v += b shl shift.toInt(); if (b < 192 || i == 11) break; shift += 6; i++ } }
            return v
        }
        fun sign(v: Long) = (v ushr 1) xor -(v and 1)
        val out = ArrayList<Pair<Long, Boolean>>()
        var ref = 0L; var first = true
        try {
            while (true) {
                var gap = sign(uv()); var count = sign(uv())
                if (gap == 0L && count == 0L) break
                var derived = false
                if (!first && gap < 0) { gap = -(gap + 1); derived = true }
                first = false
                ref += gap
                val compressed = count < 0
                val size = if (compressed) compressedSize else uncompressedSize
                if (count < 0) count = -count
                if (derived) {
                    out.add(ref to compressed)
                    repeat(count.toInt()) { val off = sign(uv()); if (includeDerived) out.add((ref + off * size) to compressed) }
                    ref += size
                } else repeat(count.toInt()) { out.add(ref to compressed); ref += size }
                if (out.size > 4096) return null
            }
        } catch (e: IndexOutOfBoundsException) { return null }
        return out
    }

    /**
     * 内联帧信息（从 frameInfoEncodings 解码的完整内联调用栈中的单帧）
     *
     * 帧顺序：从最内层（实际执行的方法）到最外层（包含方法）
     * 例如：[Random.nextInt, Array.testArray2] 表示 nextInt 被内联到 testArray2 中
     */
    data class InlineFrame(
        val sourceClassIndex: Int,      // classNames 数组的索引
        val sourceMethodNameIndex: Int, // memberNames 数组的索引
        val sourceLineNumber: Int,      // 源码行号
        /** 编码后的字节码位置(bci << 2 | 标志位)，-1 为未知。不参与相等比较 */
        val encodedBci: Long = -1
    ) {
        override fun equals(other: Any?) = other is InlineFrame &&
            other.sourceClassIndex == sourceClassIndex &&
            other.sourceMethodNameIndex == sourceMethodNameIndex &&
            other.sourceLineNumber == sourceLineNumber

        override fun hashCode() = (sourceClassIndex * 31 + sourceMethodNameIndex) * 31 + sourceLineNumber
    }

    /**
     * 遍历 codeInfoEncodings，提取所有方法入口点。
     *
     * codeInfoEncodings 是一个连续的表，codeInfoIndex 只是加速查找的索引。
     * 为了枚举所有条目，从偏移 0 开始线性扫描整个表，逐条累加 deltaIP。
     *
     * 对于每个 IP 条目：
     * 1. 检查 FS 标志 → 读取 frameSizeEncoding → 检查 METHOD_START 位（bit 0）
     * 2. 如果是方法起始点，且有帧信息 (FI != FI_NO_DEOPT)，记录入口
     * 3. 从 frameInfoEncodings 解码 sourceClassIndex 和 sourceMethodNameIndex
     */
    fun extractMethodEntryPoints(): List<MethodEntryPoint> {
        if (codeInfoEncodings.isEmpty()) {
            Logger.WARN("codeInfoEncodings is empty")
            return emptyList()
        }

        val results = mutableListOf<MethodEntryPoint>()

        Logger.INFO("Parsing codeInfoEncodings: ${codeInfoEncodings.size} bytes, " +
                "frameInfoEncodings: ${frameInfoEncodings.size} bytes")

        var totalEntries = 0
        var methodStartCount = 0

        // 线性扫描整个 codeInfoEncodings 表（从偏移 0 开始）
        var pos = 0
        var currentIP = 0L
        // frameSizeEncoding 低 3 位是标志位，其余是 totalFrameSize；FS_NO_CHANGE 表示沿用上一条
        var currentFrameSize = -1L

        while (pos + 1 < codeInfoEncodings.size) {
            // 读取 entryFlags
            val entryFlags = codeInfoEncodings[pos].toInt() and 0xFF
            pos++

            // 读取 deltaIP
            val deltaIP = codeInfoEncodings[pos].toInt() and 0xFF
            pos++

            totalEntries++

            val fs = extractFS(entryFlags)
            val ex = extractEX(entryFlags)
            val rm = extractRM(entryFlags)
            val fi = extractFI(entryFlags)

            // 读取 frameSizeEncoding
            var isMethodStart = false
            when (fs) {
                FS_SIZE_S1 -> {
                    if (pos < codeInfoEncodings.size) {
                        val sizeEnc = codeInfoEncodings[pos].toInt()
                        isMethodStart = (sizeEnc and FRAME_SIZE_METHOD_START) != 0
                        currentFrameSize = (sizeEnc and FRAME_SIZE_STATUS_MASK.inv()).toLong()
                        pos += 1
                    }
                }
                FS_SIZE_S2 -> {
                    if (pos + 1 < codeInfoEncodings.size) {
                        val sizeEnc = readShortLE(codeInfoEncodings, pos)
                        isMethodStart = (sizeEnc and FRAME_SIZE_METHOD_START) != 0
                        currentFrameSize = (sizeEnc and FRAME_SIZE_STATUS_MASK.inv()).toLong()
                        pos += 2
                    }
                }
                FS_SIZE_S4 -> {
                    if (pos + 3 < codeInfoEncodings.size) {
                        val sizeEnc = readIntLE(codeInfoEncodings, pos)
                        isMethodStart = (sizeEnc and FRAME_SIZE_METHOD_START) != 0
                        currentFrameSize = (sizeEnc and FRAME_SIZE_STATUS_MASK.inv()).toLong()
                        pos += 4
                    }
                }
                // FS_NO_CHANGE: 无数据
            }

            // 读取 exceptionOffset（有符号偏移，相对于当前 IP）
            var exceptionOffset = 0
            when (ex) {
                EX_OFFSET_S1 -> {
                    if (pos < codeInfoEncodings.size) {
                        exceptionOffset = codeInfoEncodings[pos].toInt()  // signed byte
                    }
                    pos += 1
                }
                EX_OFFSET_S2 -> {
                    if (pos + 1 < codeInfoEncodings.size) {
                        exceptionOffset = readShortLE(codeInfoEncodings, pos).toShort().toInt()  // signed short
                    }
                    pos += 2
                }
                EX_OFFSET_S4 -> {
                    if (pos + 3 < codeInfoEncodings.size) {
                        exceptionOffset = readIntLE(codeInfoEncodings, pos)  // signed int
                    }
                    pos += 4
                }
            }

            // referenceMapIndex（注意 GraalVM 21 的 RM_EMPTY_MAP=1 不占字节）
            var referenceMapIndex = -1L
            when (rm) {
                RM_EMPTY_MAP -> referenceMapIndex = -2L
                RM_INDEX_U2 -> { if (pos + 1 < codeInfoEncodings.size) referenceMapIndex = (readShortLE(codeInfoEncodings, pos).toLong() and 0xffff); pos += 2 }
                RM_INDEX_U4 -> { if (pos + 3 < codeInfoEncodings.size) referenceMapIndex = (readIntLE(codeInfoEncodings, pos).toLong() and 0xffffffffL); pos += 4 }
            }

            // 读取 frameInfoIndex（如果有）
            var frameInfoIndex = -1
            if (fi != FI_NO_DEOPT) {
                if (pos + 3 < codeInfoEncodings.size) {
                    frameInfoIndex = readIntLE(codeInfoEncodings, pos)
                }
                pos += 4
            }

            // 如果是方法起始点，从 frameInfoEncodings 解码类名和方法名索引
            if (isMethodStart && frameInfoIndex >= 0 && frameInfoEncodings.isNotEmpty()) {
                methodStartCount++

                val sourceInfo = decodeSourceIndices(frameInfoIndex)
                if (sourceInfo != null) {
                    results.add(
                        MethodEntryPoint(
                            relativeIP = currentIP,
                            absoluteAddress = codeStartAddr + currentIP,
                            frameInfoIndex = frameInfoIndex,
                            sourceClassIndex = sourceInfo.first,
                            sourceMethodNameIndex = sourceInfo.second,
                            totalFrameSize = currentFrameSize
                        )
                    )
                }
            }

            // 如果 deltaIP == 0，表示该段结束
            if (deltaIP == DELTA_END_OF_TABLE) break

            currentIP += deltaIP
        }

        Logger.INFO("Scanned $totalEntries IP entries, found $methodStartCount method starts, " +
                "resolved ${results.size} source indices")

        return results
    }

    /**
     * 遍历 codeInfoEncodings，提取所有 IP 条目（不仅仅是方法起始点）。
     *
     * 与 extractMethodEntryPoints() 不同，此方法提取所有有 frameInfoIndex 的 IP 条目。
     * 这些 IP 对应 safepoint，每个 safepoint 都有内联调用栈信息。
     *
     * @return 所有 IP 条目的列表（按地址排序）
     */
    fun extractAllIPEntries(): List<IPEntry> {
        if (codeInfoEncodings.isEmpty()) {
            return emptyList()
        }

        val results = mutableListOf<IPEntry>()
        var pos = 0
        var currentIP = 0L

        while (pos + 1 < codeInfoEncodings.size) {
            val entryFlags = codeInfoEncodings[pos].toInt() and 0xFF
            pos++
            val deltaIP = codeInfoEncodings[pos].toInt() and 0xFF
            pos++

            val fs = extractFS(entryFlags)
            val ex = extractEX(entryFlags)
            val rm = extractRM(entryFlags)
            val fi = extractFI(entryFlags)

            var isMethodStart = false
            when (fs) {
                FS_SIZE_S1 -> {
                    if (pos < codeInfoEncodings.size) {
                        val sizeEnc = codeInfoEncodings[pos].toInt()
                        isMethodStart = (sizeEnc and FRAME_SIZE_METHOD_START) != 0
                        pos += 1
                    }
                }
                FS_SIZE_S2 -> {
                    if (pos + 1 < codeInfoEncodings.size) {
                        val sizeEnc = readShortLE(codeInfoEncodings, pos)
                        isMethodStart = (sizeEnc and FRAME_SIZE_METHOD_START) != 0
                        pos += 2
                    }
                }
                FS_SIZE_S4 -> {
                    if (pos + 3 < codeInfoEncodings.size) {
                        val sizeEnc = readIntLE(codeInfoEncodings, pos)
                        isMethodStart = (sizeEnc and FRAME_SIZE_METHOD_START) != 0
                        pos += 4
                    }
                }
            }

            var exceptionOffset2 = 0
            when (ex) {
                EX_OFFSET_S1 -> {
                    if (pos < codeInfoEncodings.size) {
                        exceptionOffset2 = codeInfoEncodings[pos].toInt()
                    }
                    pos += 1
                }
                EX_OFFSET_S2 -> {
                    if (pos + 1 < codeInfoEncodings.size) {
                        exceptionOffset2 = readShortLE(codeInfoEncodings, pos).toShort().toInt()
                    }
                    pos += 2
                }
                EX_OFFSET_S4 -> {
                    if (pos + 3 < codeInfoEncodings.size) {
                        exceptionOffset2 = readIntLE(codeInfoEncodings, pos)
                    }
                    pos += 4
                }
            }

            var referenceMapIndex2 = -1L
            when (rm) {
                RM_EMPTY_MAP -> referenceMapIndex2 = -2L
                RM_INDEX_U2 -> { if (pos + 1 < codeInfoEncodings.size) referenceMapIndex2 = (readShortLE(codeInfoEncodings, pos).toLong() and 0xffff); pos += 2 }
                RM_INDEX_U4 -> { if (pos + 3 < codeInfoEncodings.size) referenceMapIndex2 = (readIntLE(codeInfoEncodings, pos).toLong() and 0xffffffffL); pos += 4 }
            }

            var frameInfoIndex = -1
            if (fi != FI_NO_DEOPT) {
                if (pos + 3 < codeInfoEncodings.size) {
                    frameInfoIndex = readIntLE(codeInfoEncodings, pos)
                }
                pos += 4
            }

            // 记录有 frameInfoIndex 或有异常处理器的 IP 条目
            if (frameInfoIndex >= 0 || exceptionOffset2 != 0) {
                results.add(
                    IPEntry(
                        relativeIP = currentIP,
                        absoluteAddress = codeStartAddr + currentIP,
                        frameInfoIndex = frameInfoIndex,
                        isMethodStart = isMethodStart,
                        exceptionOffset = exceptionOffset2,
                        referenceMapIndex = referenceMapIndex2
                    )
                )
            }

            if (deltaIP == DELTA_END_OF_TABLE) break
            currentIP += deltaIP
        }

        return results
    }

    /**
     * 从 frameInfoEncodings 的指定位置读取一帧的压缩数据（不含 sourceClassIndex）。
     *
     * 读取：encodedSourceMethodNameIndex, [successorByteIndex], encodedSourceLineNumber,
     *       encodedBci, methodId
     *
     * @return CompressedFrameData 包含解码后的字段及消耗字节数后的新位置
     */
    private data class CompressedFrameData(
        val classIndex: Int,
        val nameIndex: Int,
        val lineNumber: Int,
        val encodedBci: Long,
        val successorIndex: Int,
        val isDone: Boolean,
        val endPos: Int
    )

    /**
     * 解码单帧压缩数据：
     * - GraalVM 21 (`methodTableResolver == null`)：firstEntry = sourceClassIndex，后续为
     *   encodedSourceMethodNameIndex, encodedSourceLineNumber, encodedBci(UV), methodId(SVInt), [successor(SVInt)]
     * - GraalVM 25+ (`methodTableResolver != null`)：firstEntry = methodId (相对 methodTableFirstId)，后续为
     *   encodedSourceLineNumber(SVInt), compressedBci(SV), [successor(SVInt)]；
     *   类名与方法名索引通过 methodTable 解析。
     */
    private fun readCompressedFrameData(firstEntry: Int, startPos: Int): CompressedFrameData {
        var pos = startPos
        val resolver = methodTableResolver
        if (resolver != null) {
            val resolved = resolver(firstEntry + methodTableFirstId)
            val classIndex = resolved?.first ?: -1
            val nameIndex = resolved?.second ?: -1

            // encodedSourceLineNumber (SVInt)
            require(pos in frameInfoEncodings.indices)
            val (encLineNum, lnLen) = readSVInt(frameInfoEncodings, pos)
            pos += lnLen
            val lineNumber = Math.abs(encLineNum.toInt()) - COMPRESSED_SOURCE_LINE_ADDEND
            val isDone = encLineNum < 0

            // compressedBci (SV): < 0 表示紧跟 uniqueSharedFrameSuccessor
            require(pos in frameInfoEncodings.indices)
            val (compressedBci, bciLen) = readSVInt(frameInfoEncodings, pos)
            pos += bciLen
            val encodedBci = if (compressedBci < 0) -(compressedBci + COMPRESSED_UNIQUE_SUCCESSOR_ADDEND) else compressedBci

            val successorIndex = if (compressedBci < 0) {
                require(pos in frameInfoEncodings.indices)
                val (successor, bytes) = readSVInt(frameInfoEncodings, pos)
                pos += bytes
                successor.toInt()
            } else NO_SUCCESSOR_INDEX
            require(!isDone || successorIndex == NO_SUCCESSOR_INDEX)

            return CompressedFrameData(classIndex, nameIndex, lineNumber, encodedBci, successorIndex, isDone, pos)
        }

        // GraalVM 21 格式：firstEntry 即 sourceClassIndex
        // encodedSourceMethodNameIndex (SVInt)
        require(pos in frameInfoEncodings.indices)
        val (encNameIdx, nmLen) = readSVInt(frameInfoEncodings, pos)
        pos += nmLen

        val nameIndex = if (encNameIdx < 0) -(encNameIdx.toInt() + COMPRESSED_UNIQUE_SUCCESSOR_ADDEND) else encNameIdx.toInt()

        // encodedSourceLineNumber (SVInt)
        require(pos in frameInfoEncodings.indices)
        val (encLineNum, lnLen) = readSVInt(frameInfoEncodings, pos)
        pos += lnLen
        val lineNumber = Math.abs(encLineNum.toInt()) - COMPRESSED_SOURCE_LINE_ADDEND
        val isDone = encLineNum < 0

        // encodedBci (UV)：bci << 2 加两位标志(调用中、重新抛出)
        require(pos in frameInfoEncodings.indices)
        val (encBci, bciLen) = readUV(frameInfoEncodings, pos)
        pos += bciLen

        // methodId (SVInt) — 消费但不使用
        require(pos in frameInfoEncodings.indices)
        val (_, midLen) = readSVInt(frameInfoEncodings, pos)
        pos += midLen

        // GraalVM writes the optional successor AFTER line, BCI and methodId.
        // Reading it before the line shifts every field and follows arbitrary bytes.
        val successorIndex = if (encNameIdx < 0) {
            require(pos in frameInfoEncodings.indices)
            val (successor, bytes) = readSVInt(frameInfoEncodings, pos)
            pos += bytes
            successor.toInt()
        } else NO_SUCCESSOR_INDEX
        require(!isDone || successorIndex == NO_SUCCESSOR_INDEX)

        return CompressedFrameData(firstEntry, nameIndex, lineNumber, encBci, successorIndex, isDone, pos)
    }

    /**
     * 解码 frameInfoEncodings 中完整的内联调用栈。
     *
     * 精确复现 GraalVM 21 FrameInfoDecoder.decodeCompressedFrameInfo 的算法：
     *
     * 每次循环迭代解码 **恰好一帧**。帧链导航通过 successorIndex 实现：
     *   - 如果上一帧设置了 successorIndex，则跳转到该绝对字节偏移读取下一帧，
     *     读取完成后恢复流位置（save/restore 语义，支持帧数据共享）。
     *   - 如果没有 successor，则从当前流位置顺序读取下一帧。
     *   - 链终止条件：encodedSourceLineNumber < 0（isDone=true），
     *     此时 GraalVM 断言 successorIndex == NO_SUCCESSOR_INDEX_MARKER(-1)。
     *
     * 共享帧指针（sourceClassIndex < -1）：
     *   - 整帧数据（class, method, line, bci, methodId, 可能的 successor）存储在共享位置
     *   - 按 GraalVM 断言，共享帧指针只在没有活跃 successor 时出现
     *   - 读取后恢复流位置到共享指针值之后（主流仅消费一个 SVInt）
     *
     * successorByteIndex 是 frameInfoEncodings 中的 **绝对字节偏移**。
     *
     * 帧顺序：从最内层（被内联的方法）到最外层（包含方法/编译根）
     *
     * @param frameInfoIndex frameInfoEncodings 中的起始位置
     * @return 内联帧列表（从最内层到最外层），如果解码失败返回 null
     */
    fun decodeCompressedInlineStack(frameInfoIndex: Int): List<InlineFrame>? {
        if (frameInfoIndex < 0 || frameInfoIndex >= frameInfoEncodings.size) return null

        try {
            val frames = mutableListOf<InlineFrame>()
            var pos = frameInfoIndex

            // 读取 firstValue（对应 GraalVM 的 state.firstValue = readBuffer.getSVInt()）
            val (firstCheck, firstLen) = readSVInt(frameInfoEncodings, pos)
            if (firstCheck.toInt() == UNCOMPRESSED_FRAME_SLICE_MARKER) {
                return null // 非压缩帧格式，暂不支持
            }
            val firstValue = firstCheck.toInt()
            pos += firstLen

            // 状态变量（对应 GraalVM 的 FrameInfoState）
            var isFirstFrame = true
            var isDone = false
            var successorIndex = NO_SUCCESSOR_INDEX  // -1

            // 注意：不使用 visited 集合检测 successor 重复访问！
            // GraalVM 编码中，同一 slice 内不同帧可以合法地指向相同的 successor 偏移
            // （例如两个不同的 PrintStream.println 帧可共享同一 successor）。
            // 终止完全依赖 isDone（encodedSourceLineNumber < 0）和安全帧数限制。

            while (!isDone) {
                var bufferIndexToRestore = -1

                // 如果上一帧设置了 successor，跳转到该位置读取（save/restore 语义）
                if (successorIndex != NO_SUCCESSOR_INDEX) {
                    if (successorIndex < 0 || successorIndex >= frameInfoEncodings.size) return null
                    bufferIndexToRestore = pos
                    pos = successorIndex
                }

                // 读取 firstEntry（sourceClassIndex 或共享帧指针）
                val firstEntry: Int
                if (isFirstFrame) {
                    firstEntry = firstValue
                } else {
                    if (pos < 0 || pos >= frameInfoEncodings.size) return null
                    val (fe, feLen) = readSVInt(frameInfoEncodings, pos)
                    firstEntry = fe.toInt()
                    pos += feLen
                }

                var classIndex: Int
                var nameIndex: Int
                var lineNumber: Int
                var encodedBci = -1L

                if (firstEntry < UNCOMPRESSED_FRAME_SLICE_MARKER) {
                    // 共享帧指针（GraalVM 断言：此时不能有活跃 successor）
                    val sharedOffset = -(firstEntry + COMPRESSED_FRAME_POINTER_ADDEND)
                    if (sharedOffset < 0 || sharedOffset >= frameInfoEncodings.size) return null

                    // 保存当前位置，跳转到共享位置
                    val savedPos = pos
                    pos = sharedOffset

                    // 从共享位置读取 firstField (GraalVM 21: sourceClassIndex; GraalVM 25+: methodId)
                    val (shFirst, shFirstLen) = readSVInt(frameInfoEncodings, pos)
                    pos += shFirstLen

                    // 从共享位置读取剩余帧数据（含 successor 和 isDone）
                    val frameData = readCompressedFrameData(shFirst.toInt(), pos)
                    classIndex = frameData.classIndex
                    nameIndex = frameData.nameIndex
                    lineNumber = frameData.lineNumber
                    encodedBci = frameData.encodedBci
                    successorIndex = frameData.successorIndex
                    isDone = frameData.isDone

                    // 恢复到共享指针值之后的位置
                    pos = savedPos
                    bufferIndexToRestore = -1  // 已恢复，不再需要末尾恢复
                } else if (firstEntry == UNCOMPRESSED_FRAME_SLICE_MARKER) {
                    return null
                } else {
                    // 直接条目：读取帧数据并前进流位置
                    val frameData = readCompressedFrameData(firstEntry, pos)
                    classIndex = frameData.classIndex
                    nameIndex = frameData.nameIndex
                    lineNumber = frameData.lineNumber
                    encodedBci = frameData.encodedBci
                    successorIndex = frameData.successorIndex
                    isDone = frameData.isDone
                    pos = frameData.endPos  // 流位置前进到帧数据之后
                }

                // 如果之前为了 successor 跳转保存了位置，现在恢复
                if (bufferIndexToRestore != -1) {
                    pos = bufferIndexToRestore
                }

                if (classIndex >= 0 && nameIndex >= 0) {
                    frames.add(InlineFrame(classIndex, nameIndex, lineNumber, encodedBci))
                }

                isFirstFrame = false

                // 安全限制
                if (frames.size > 50) return null
            }

            return frames.ifEmpty { null }
        } catch (t: Throwable) {
            Logger.DEBUG("Error decoding inline stack at frameInfoIndex=$frameInfoIndex: ${t.message}")
            return null
        }
    }

    /**
     * 带诊断输出的解码（用于调试）。
     */
    fun decodeCompressedInlineStackDebug(frameInfoIndex: Int): List<InlineFrame>? {
        if (frameInfoIndex < 0 || frameInfoIndex >= frameInfoEncodings.size) return null

        try {
            val frames = mutableListOf<InlineFrame>()
            var pos = frameInfoIndex

            val (firstCheck, firstLen) = readSVInt(frameInfoEncodings, pos)
            if (firstCheck.toInt() == UNCOMPRESSED_FRAME_SLICE_MARKER) {
                println("  [DEBUG] frameInfoIndex=$frameInfoIndex: UNCOMPRESSED_FRAME_SLICE_MARKER")
                return null
            }
            val firstValue = firstCheck.toInt()
            pos += firstLen
            println("  [DEBUG] frameInfoIndex=$frameInfoIndex, firstValue=$firstValue, pos after firstValue=$pos")

            var isFirstFrame = true
            var isDone = false
            var successorIndex = NO_SUCCESSOR_INDEX
            val visitedSuccessors = mutableSetOf<Int>()
            var iteration = 0

            while (!isDone) {
                iteration++
                var bufferIndexToRestore = -1

                if (successorIndex != NO_SUCCESSOR_INDEX) {
                    if (successorIndex < 0 || successorIndex >= frameInfoEncodings.size) {
                        println("  [DEBUG] iter=$iteration: successor $successorIndex out of bounds, BREAK")
                        break
                    }
                    if (!visitedSuccessors.add(successorIndex)) {
                        println("  [DEBUG] iter=$iteration: successor $successorIndex already visited, BREAK")
                        break
                    }
                    bufferIndexToRestore = pos
                    pos = successorIndex
                    println("  [DEBUG] iter=$iteration: jump to successor=$successorIndex, saved pos=$bufferIndexToRestore")
                }

                val firstEntry: Int
                if (isFirstFrame) {
                    firstEntry = firstValue
                    println("  [DEBUG] iter=$iteration: isFirstFrame, firstEntry=$firstEntry")
                } else {
                    if (pos < 0 || pos >= frameInfoEncodings.size) {
                        println("  [DEBUG] iter=$iteration: pos=$pos out of bounds, BREAK")
                        break
                    }
                    val (fe, feLen) = readSVInt(frameInfoEncodings, pos)
                    firstEntry = fe.toInt()
                    pos += feLen
                    println("  [DEBUG] iter=$iteration: read firstEntry=$firstEntry from pos=${pos - feLen}, new pos=$pos")
                }

                var classIndex: Int
                var nameIndex: Int
                var lineNumber: Int
                var encodedBci = -1L

                if (firstEntry < UNCOMPRESSED_FRAME_SLICE_MARKER) {
                    val sharedOffset = -(firstEntry + COMPRESSED_FRAME_POINTER_ADDEND)
                    println("  [DEBUG] iter=$iteration: SHARED POINTER → offset=$sharedOffset")
                    if (sharedOffset < 0 || sharedOffset >= frameInfoEncodings.size) break
                    val savedPos = pos
                    pos = sharedOffset
                    val (shFirst, shFirstLen) = readSVInt(frameInfoEncodings, pos)
                    pos += shFirstLen
                    val frameData = readCompressedFrameData(shFirst.toInt(), pos)
                    classIndex = frameData.classIndex
                    nameIndex = frameData.nameIndex
                    lineNumber = frameData.lineNumber
                    encodedBci = frameData.encodedBci
                    successorIndex = frameData.successorIndex
                    isDone = frameData.isDone
                    pos = savedPos
                    bufferIndexToRestore = -1
                    println("  [DEBUG] iter=$iteration: shared data: class=$classIndex, name=$nameIndex, line=$lineNumber, succ=$successorIndex, isDone=$isDone, restored pos=$pos")
                } else if (firstEntry == UNCOMPRESSED_FRAME_SLICE_MARKER) {
                    println("  [DEBUG] iter=$iteration: UNCOMPRESSED_MARKER, BREAK")
                    break
                } else {
                    val frameData = readCompressedFrameData(firstEntry, pos)
                    classIndex = frameData.classIndex
                    nameIndex = frameData.nameIndex
                    lineNumber = frameData.lineNumber
                    encodedBci = frameData.encodedBci
                    successorIndex = frameData.successorIndex
                    isDone = frameData.isDone
                    pos = frameData.endPos
                    println("  [DEBUG] iter=$iteration: DIRECT class=$classIndex, name=$nameIndex, line=$lineNumber, succ=$successorIndex, isDone=$isDone, endPos=$pos")
                }

                if (bufferIndexToRestore != -1) {
                    pos = bufferIndexToRestore
                    println("  [DEBUG] iter=$iteration: RESTORE pos=$pos")
                }

                if (classIndex >= 0 && nameIndex >= 0) {
                    frames.add(InlineFrame(classIndex, nameIndex, lineNumber, encodedBci))
                }
                isFirstFrame = false
                if (frames.size > 20) {
                    println("  [DEBUG] iter=$iteration: SAFETY LIMIT 20 reached, BREAK")
                    break
                }
            }

            println("  [DEBUG] result: ${frames.size} frames")
            return frames.ifEmpty { null }
        } catch (t: Throwable) {
            println("  [DEBUG] ERROR: ${t.message}")
            return null
        }
    }

    /**
     * 从 frameInfoEncodings 解码 sourceClassIndex 和 sourceMethodNameIndex。
     *
     * GraalVM 21 压缩帧格式（CompressedFrameInfoEncodingMetadata）：
     *   第 1 个 SVInt = sourceClassIndex
     *     如果 == UNCOMPRESSED_FRAME_SLICE_MARKER (-1): 非压缩格式，需要不同解码
     *     如果 < -1: 共享帧指针，需要跳转解码
     *     如果 >= 0: 直接的 sourceClassIndex
     *   第 2 个 SVInt = encodedSourceMethodNameIndex
     *     如果 < 0: sourceMethodNameIndex = -(value + COMPRESSED_UNIQUE_SUCCESSOR_ADDEND)
     *     如果 >= 0: sourceMethodNameIndex = value
     *
     * @param frameInfoIndex frameInfoEncodings 中的起始位置
     * @return Pair(sourceClassIndex, sourceMethodNameIndex)，失败返回 null
     */
    private fun decodeSourceIndices(frameInfoIndex: Int): Pair<Int, Int>? {
        if (frameInfoIndex < 0 || frameInfoIndex >= frameInfoEncodings.size) {
            return null
        }

        try {
            var pos = frameInfoIndex

            // 读取第 1 个 SVInt: sourceClassIndex (or shared frame pointer)
            val (firstValue, firstLen) = readSVInt(frameInfoEncodings, pos)
            pos += firstLen

            if (firstValue.toInt() == UNCOMPRESSED_FRAME_SLICE_MARKER) {
                // 非压缩帧切片 — 格式不同，暂时跳过
                return decodeUncompressedSourceIndices(pos)
            }

            var firstField: Int
            var readPos: Int

            if (firstValue < UNCOMPRESSED_FRAME_SLICE_MARKER) {
                // 共享帧指针: 跳转到 -(value + COMPRESSED_FRAME_POINTER_ADDEND) 位置
                val sharedOffset = -(firstValue.toInt() + COMPRESSED_FRAME_POINTER_ADDEND)
                if (sharedOffset < 0 || sharedOffset >= frameInfoEncodings.size) return null

                val (sharedVal, sharedLen) = readSVInt(frameInfoEncodings, sharedOffset)
                firstField = sharedVal.toInt()
                readPos = sharedOffset + sharedLen
            } else {
                firstField = firstValue.toInt()
                readPos = pos
            }

            val resolver = methodTableResolver
            if (resolver != null) {
                return resolver(firstField + methodTableFirstId)
            }

            val sourceClassIndex = firstField

            // 读取第 2 个 SVInt: encodedSourceMethodNameIndex
            if (readPos >= frameInfoEncodings.size) return null
            val (encodedMethodNameIdx, _) = readSVInt(frameInfoEncodings, readPos)

            // 解码 methodNameIndex
            val sourceMethodNameIndex = if (encodedMethodNameIdx < 0) {
                -(encodedMethodNameIdx.toInt() + COMPRESSED_UNIQUE_SUCCESSOR_ADDEND)
            } else {
                encodedMethodNameIdx.toInt()
            }

            if (sourceClassIndex < 0 || sourceMethodNameIndex < 0) return null

            return Pair(sourceClassIndex, sourceMethodNameIndex)
        } catch (_: Throwable) {
            return null
        }
    }

    /**
     * 解码非压缩帧的 sourceClassIndex 和 sourceMethodNameIndex。
     *
     * 非压缩帧格式（来自 decodeUncompressedFrameInfo）：
     *   UV encodedBci
     *   UVInt numLocks
     *   UVInt numLocals
     *   UVInt numStack
     *   SVInt deoptMethodIndex
     *   UVInt curValueInfosLength
     *   ... (value infos)
     *   ... (virtual objects if first frame)
     *   SVInt sourceClassIndex
     *   SVInt sourceMethodNameIndex
     *   SVInt sourceLineNumber
     *   UVInt sourceMethodId
     *
     * 这个格式太复杂，跳过值解析部分很困难。返回 null 表示无法解析。
     */
    private fun decodeUncompressedSourceIndices(pos: Int): Pair<Int, Int>? {
        // 非压缩帧格式太复杂（包含 value infos 和 virtual objects）
        // 大多数方法入口使用压缩格式，所以这里返回 null 是可以接受的
        return null
    }

    /**
     * 读取 UV（无符号变长整数）编码 — GraalVM Pack200 UNSIGNED5 格式。
     *
     * GraalVM 使用修改版的 Pack200 UNSIGNED5 编码（来自 AbstractTypeReader / UnsafeArrayTypeWriter）：
     *   NUM_LOW_CODES = 192  — 字节值 0-191 是终止码（直接值）
     *   NUM_HIGH_CODES = 64  — 字节值 192-255 是延续码
     *   HIGH_WORD_SHIFT = 6  — 延续码每次贡献 6 位数据
     *   MAX_BYTES = 5        — 最多 5 个字节
     *
     * 读取算法（来自 AbstractTypeReader.read() + readPacked()）：
     *   b0 = getU1()
     *   如果 b0 < 192: 返回 b0（单字节终止）
     *   否则: sum = b0, shift = 6
     *     循环读取后续字节 b:
     *       sum += b << shift
     *       如果 b < 192 或已读 MAX_BYTES 个字节: 返回 sum
     *       shift += 6
     *
     * @return Pair<解码值, 消耗的字节数>
     */
    private fun readUV(data: ByteArray, offset: Int): Pair<Long, Int> {
        if (offset >= data.size) return Pair(0L, 0)

        val b0 = data[offset].toInt() and 0xFF
        if (b0 < NUM_LOW_CODES) {
            // 单字节终止码
            return Pair(b0.toLong(), 1)
        }

        // 多字节 packed 编码
        var sum = b0.toLong()
        var shift = HIGH_WORD_SHIFT  // = 6
        var pos = offset + 1
        for (i in 2..MAX_BYTES) {
            if (pos >= data.size) break
            val b = data[pos].toInt() and 0xFF
            pos++
            sum += b.toLong() shl shift
            if (b < NUM_LOW_CODES || i == MAX_BYTES) {
                return Pair(sum, pos - offset)
            }
            shift += HIGH_WORD_SHIFT
        }
        return Pair(sum, pos - offset)
    }

    /**
     * 读取 SVInt（带符号的变长整数）编码 — GraalVM Pack200 SIGNED5 格式。
     *
     * SVInt = ZigZag(UV)
     * 写入时: encodeSign(value) = (value << 1) ^ (value >> 63)，然后写入为 UV
     * 读取时: 先读 UV，然后 decodeSign(value) = (value >>> 1) ^ -(value & 1)
     *
     * @return Pair<解码值, 消耗的字节数>
     */
    private fun readSVInt(data: ByteArray, offset: Int): Pair<Long, Int> {
        val (unsigned, bytesRead) = readUV(data, offset)
        // ZigZag 解码
        val decoded = (unsigned ushr 1) xor -(unsigned and 1)
        return Pair(decoded, bytesRead)
    }

    /**
     * 读取 little-endian short
     */
    private fun readShortLE(data: ByteArray, offset: Int): Int {
        return (data[offset].toInt() and 0xFF) or
                ((data[offset + 1].toInt() and 0xFF) shl 8)
    }

    /**
     * 读取 little-endian int
     */
    private fun readIntLE(data: ByteArray, offset: Int): Int {
        return (data[offset].toInt() and 0xFF) or
                ((data[offset + 1].toInt() and 0xFF) shl 8) or
                ((data[offset + 2].toInt() and 0xFF) shl 16) or
                ((data[offset + 3].toInt() and 0xFF) shl 24)
    }
}
