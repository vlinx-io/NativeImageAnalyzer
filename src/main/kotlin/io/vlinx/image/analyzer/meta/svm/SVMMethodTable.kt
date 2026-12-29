package io.vlinx.image.analyzer.meta.svm

import io.vlinx.logging.Logger
import java.nio.ByteBuffer
import java.nio.ByteOrder


/**
 * 解码 GraalVM NativeImage 的 methodTable 字节数组。
 *
 * methodTable 编码格式（来自 CodeInfoEncoder.Encoders.encodeMethodTable）：
 *
 * 每条 entry 具有固定大小：
 *   classIndex:  u2（如果 classes.length <= 0xFFFF）或 u4
 *   nameIndex:   u2（如果 memberNames.length <= 0xFFFF）或 u4
 *
 * 如果 shouldEncodeAllMethodMetadata() 为 true（仅在启用 JFR 且未启用 JIT 时），
 * 还包括：
 *   signatureIndex: u2 或 u4
 *   modifiers: s2
 *
 * entry[0] 总是无效条目（methodId=0 表示无效）。
 *
 * 解码结果为 methodId → (className, methodName) 的映射表。
 *
 * @see CodeInfoDecoder.fillSourceFields
 * @author vlinx <vlinx@vlinx.io>
 */
class SVMMethodTable(
    private val methodTableData: ByteArray,
    private val classNames: List<String>,
    private val memberNames: List<String>,
    private val methodTableFirstId: Int = 0
) {

    /**
     * 方法条目
     */
    data class MethodEntry(
        val methodId: Int,
        val classIndex: Int,
        val nameIndex: Int,
        val className: String,
        val methodName: String
    ) {
        /**
         * 获取全限定方法名
         */
        fun qualifiedName(): String {
            return if (className.isNotBlank()) "$className.$methodName" else methodName
        }

        override fun toString(): String {
            return "MethodEntry(id=$methodId, $className.$methodName)"
        }
    }

    /**
     * 是否使用短（2字节）class 索引
     */
    private val shortClassIndexes: Boolean = classNames.size <= 0xFFFF

    /**
     * 是否使用短（2字节）name 索引
     */
    private val shortNameIndexes: Boolean = memberNames.size <= 0xFFFF

    /**
     * 解码 methodTable，返回所有有效的方法条目
     */
    fun decode(): List<MethodEntry> {
        if (methodTableData.isEmpty()) {
            Logger.WARN("methodTable data is empty")
            return emptyList()
        }

        val classBytes = if (shortClassIndexes) 2 else 4
        val nameBytes = if (shortNameIndexes) 2 else 4

        // 基本 entry 大小：classIndex + nameIndex
        val baseEntrySize = classBytes + nameBytes

        // 检测是否包含额外的 signature 和 modifiers 字段
        // 如果 methodTableData.size 不是 baseEntrySize 的整数倍，
        // 可能包含 signature + modifiers
        val hasExtraFields = detectExtraFields(baseEntrySize)
        val entrySize = if (hasExtraFields) {
            // signatureIndex (同 class 的大小策略) + modifiers (s2)
            baseEntrySize + (if (shortClassIndexes) 2 else 4) + 2
        } else {
            baseEntrySize
        }

        if (methodTableData.size % entrySize != 0) {
            Logger.WARN(
                "methodTable size (${methodTableData.size}) is not a multiple of " +
                        "entry size ($entrySize). Trying base entry size ($baseEntrySize)..."
            )
            // 回退到基本大小
            return decodeWithEntrySize(baseEntrySize)
        }

        return decodeWithEntrySize(entrySize)
    }

    private fun decodeWithEntrySize(entrySize: Int): List<MethodEntry> {
        val classBytes = if (shortClassIndexes) 2 else 4
        val nameBytes = if (shortNameIndexes) 2 else 4

        val buffer = ByteBuffer.wrap(methodTableData).order(ByteOrder.LITTLE_ENDIAN)
        val methods = mutableListOf<MethodEntry>()
        var methodId = methodTableFirstId

        val entryCount = methodTableData.size / entrySize

        Logger.INFO(
            "Decoding methodTable: ${methodTableData.size} bytes, " +
                    "entrySize=$entrySize, entryCount=$entryCount, " +
                    "shortClass=$shortClassIndexes, shortName=$shortNameIndexes"
        )

        for (i in 0 until entryCount) {
            val pos = i * entrySize
            buffer.position(pos)

            val classIndex = if (shortClassIndexes) {
                buffer.getShort().toInt() and 0xFFFF
            } else {
                buffer.getInt()
            }

            val nameIndex = if (shortNameIndexes) {
                buffer.getShort().toInt() and 0xFFFF
            } else {
                buffer.getInt()
            }

            // 跳过 entry[0]（无效条目，methodId=0 或 methodTableFirstId）
            if (i > 0 && classIndex >= 0 && nameIndex >= 0) {
                val className = if (classIndex < classNames.size) classNames[classIndex] else "unknown_class_$classIndex"
                val methodName = if (nameIndex < memberNames.size) memberNames[nameIndex] else "unknown_method_$nameIndex"

                // 跳过 INVALID 条目（className 为空或 methodName 为空）
                if (className.isNotBlank() && methodName.isNotBlank()) {
                    methods.add(
                        MethodEntry(
                            methodId = methodId,
                            classIndex = classIndex,
                            nameIndex = nameIndex,
                            className = className,
                            methodName = methodName
                        )
                    )
                }
            }

            methodId++
        }

        Logger.INFO("Decoded ${methods.size} method entries from methodTable")
        return methods
    }

    /**
     * 检测 methodTable 是否包含额外字段（signature + modifiers）
     */
    private fun detectExtraFields(baseEntrySize: Int): Boolean {
        if (methodTableData.size % baseEntrySize == 0) {
            return false
        }

        // 尝试含 signature(u2/u4) + modifiers(s2) 的大小
        val signatureBytes = if (shortClassIndexes) 2 else 4  // 实际应该看 otherStrings 的大小
        val extendedSize = baseEntrySize + signatureBytes + 2

        if (methodTableData.size % extendedSize == 0) {
            Logger.INFO("Detected extended method table with signature and modifiers fields")
            return true
        }

        // 还是用 baseEntrySize，可能有 padding
        return false
    }

    /**
     * 通过 methodId 查找方法名
     */
    fun getMethodById(entries: List<MethodEntry>, methodId: Int): MethodEntry? {
        return entries.find { it.methodId == methodId }
    }
}
