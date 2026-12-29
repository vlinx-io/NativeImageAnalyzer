package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.ir2.analysis.IR2EqualsRegion


/**
 * 字段布局推断器
 *
 * 基于 IR0 文本中的 this/rdi 偏移访问模式，推断类字段偏移和类型。
 *
 * 类型推断策略：
 * - 指令宽度：dword=4字节(int/float), qword=8字节(long/double/ref),
 *              byte=1字节(byte/boolean), word=2字节(short/char)
 * - 浮点指令：movss=float, movsd=double
 * - 压缩指针解压 (>>5, <<3) 模式 → Object引用
 */
object FieldLayoutAnalyzer {

    data class InferredField(
        val offset: Int,
        val name: String,
        val type: String,
        val accessCount: Int
    )

    /** 匹配对象字段访问指令：mov/cmp/movss/movsd ... [rdi+offset] */
    private val fieldAccessPattern = Regex(
        """(\w+)\s+(\w+),\s*(?:(byte|word|dword|qword)\s+ptr\s+)?\[(?:rdi|this)\s*\+\s*(0x[0-9a-fA-F]+|\d+)\]"""
    )

    /** 匹配 store 到字段：mov [rdi+offset], src */
    private val fieldStorePattern = Regex(
        """(\w+)\s+(?:(byte|word|dword|qword)\s+ptr\s+)?\[(?:rdi|this)\s*\+\s*(0x[0-9a-fA-F]+|\d+)\],\s*(\w+)"""
    )

    fun inferFromMethods(methods: List<ProgramAnalyzer.MethodResult>): List<InferredField> {
        val offsetInfo = linkedMapOf<Int, FieldAccessInfo>()
        val semanticHints = linkedMapOf<Int, SemanticFieldHint>()

        for (mr in methods) {
            val result = mr.result ?: continue
            if (result.fromCore) continue
            val ir0 = result.ir0

            // 提取 load 模式
            for (m in fieldAccessPattern.findAll(ir0)) {
                val insn = m.groupValues[1]       // mov, movss, movsd, cmp, movzx...
                val destReg = m.groupValues[2]     // eax, rax, xmm0, ...
                val sizeHint = m.groupValues[3]    // byte, word, dword, qword, or ""
                val rawOffset = m.groupValues[4]
                val offset = parseOffset(rawOffset) ?: continue
                if (offset < 0x10) continue

                val info = offsetInfo.getOrPut(offset) { FieldAccessInfo() }
                info.count++
                info.addTypeHint(insn, destReg, sizeHint)
            }

            // 提取 store 模式
            for (m in fieldStorePattern.findAll(ir0)) {
                val insn = m.groupValues[1]
                val sizeHint = m.groupValues[2]
                val rawOffset = m.groupValues[3]
                val offset = parseOffset(rawOffset) ?: continue
                if (offset < 0x10) continue

                val info = offsetInfo.getOrPut(offset) { FieldAccessInfo() }
                info.count++
                info.addStoreHint(insn, sizeHint)
            }

            for (region in result.ir2Model.regions.filterIsInstance<IR2EqualsRegion>()) {
                for (field in region.semanticFields) {
                    val offset = parseSemanticOffset(field.fieldPath) ?: continue
                    val hint = semanticHints.getOrPut(offset) {
                        SemanticFieldHint(offset = offset, name = field.alias, type = inferSemanticType(field.roles))
                    }
                    hint.accessCount++
                    if (field.alias != field.fieldPath) {
                        hint.name = field.alias
                    }
                    val semanticType = inferSemanticType(field.roles)
                    if (semanticType != "Object") {
                        hint.type = semanticType
                    }
                }
            }
        }

        return (offsetInfo.keys + semanticHints.keys)
            .sorted()
            .map { offset ->
                val info = offsetInfo[offset]
                val semantic = semanticHints[offset]
                InferredField(
                    offset = offset,
                    name = semantic?.name ?: "field_0x${offset.toString(16)}",
                    type = semantic?.type ?: info?.inferType() ?: "Object",
                    accessCount = (info?.count ?: 0) + (semantic?.accessCount ?: 0)
                )
            }
    }

    private data class SemanticFieldHint(
        val offset: Int,
        var name: String,
        var type: String,
        var accessCount: Int = 0
    )

    private class FieldAccessInfo {
        var count = 0
        val sizeHints = mutableListOf<Int>()      // 1, 2, 4, 8
        var isFloat = false
        var isDouble = false
        var isRef = false  // compressed pointer pattern

        fun addTypeHint(insn: String, destReg: String, sizeHint: String) {
            when (insn.lowercase()) {
                "movss" -> { isFloat = true; sizeHints.add(4) }
                "movsd" -> { isDouble = true; sizeHints.add(8) }
                "movzx" -> {
                    // movzx typically for byte/short/char/boolean
                    when (sizeHint) {
                        "byte" -> sizeHints.add(1)
                        "word" -> sizeHints.add(2)
                        else -> sizeHints.add(inferSizeFromReg(destReg))
                    }
                }
                else -> {
                    if (sizeHint.isNotEmpty()) {
                        sizeHints.add(sizeFromHint(sizeHint))
                    } else {
                        sizeHints.add(inferSizeFromReg(destReg))
                    }
                }
            }
        }

        fun addStoreHint(insn: String, sizeHint: String) {
            when (insn.lowercase()) {
                "movss" -> { isFloat = true; sizeHints.add(4) }
                "movsd" -> { isDouble = true; sizeHints.add(8) }
                else -> {
                    if (sizeHint.isNotEmpty()) {
                        sizeHints.add(sizeFromHint(sizeHint))
                    }
                }
            }
        }

        fun inferType(): String {
            if (isFloat) return "float"
            if (isDouble) return "double"

            val dominantSize = sizeHints.groupBy { it }.maxByOrNull { it.value.size }?.key
            return when (dominantSize) {
                1 -> "byte"      // could be boolean
                2 -> "short"     // could be char
                4 -> "int"       // 4-byte: int or compressed ref
                8 -> "long"      // 8-byte: long or uncompressed ref
                else -> "Object"
            }
        }

        private fun sizeFromHint(hint: String): Int = when (hint) {
            "byte" -> 1
            "word" -> 2
            "dword" -> 4
            "qword" -> 8
            else -> 4
        }

        private fun inferSizeFromReg(reg: String): Int {
            val r = reg.lowercase()
            return when {
                r.startsWith("xmm") -> 4  // could be float/double
                r.startsWith("r") && !r.endsWith("d") && !r.endsWith("w") && !r.endsWith("b") -> 8
                r.startsWith("e") -> 4
                r.length == 2 && r.endsWith("l") -> 1
                r.length == 2 && r.endsWith("x") -> 4
                else -> 4
            }
        }
    }

    private fun parseOffset(raw: String): Int? {
        return try {
            if (raw.startsWith("0x", ignoreCase = true)) {
                raw.substring(2).toInt(16)
            } else {
                raw.toInt()
            }
        } catch (_: Throwable) {
            null
        }
    }

    private fun parseSemanticOffset(fieldPath: String): Int? {
        val raw = Regex("""\.field@\+(0x[0-9a-fA-F]+|\d+)""")
            .find(fieldPath)
            ?.groupValues
            ?.getOrNull(1)
            ?: return null
        return parseOffset(raw)
    }

    private fun inferSemanticType(roles: List<String>): String {
        return when {
            roles.contains("string-like") -> "String"
            roles.contains("value-field") -> "int"
            roles.contains("nullable-object") -> "Object"
            else -> "Object"
        }
    }
}
