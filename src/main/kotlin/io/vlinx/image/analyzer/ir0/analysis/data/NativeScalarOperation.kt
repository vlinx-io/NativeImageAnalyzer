package io.vlinx.image.analyzer.ir0.analysis.data

/** A machine-width operation kept structural across the assembly text grammar. */
class NativeScalarOperation(val operation: String, val bytes: Int, val arguments: List<Any?>) {
    init { require(bytes == 4 || bytes == 8) }
    val type: String get() = if (operation.startsWith("flagSelectRef:")) operation.substringAfterLast(':')
        else if (bytes == 4) "int" else "long"

    fun parts(values: List<Any>): List<Any> {
        fun cast(value: Any, type: String): List<Any> = listOf("($type) (", value, ")")
        if (operation == "argumentLength") return listOf("args.length")
        if (operation.startsWith("integer:")) {
            val op = operation.removePrefix("integer:")
            val symbols = mapOf("add" to "+", "sub" to "-", "imul" to "*", "and" to "&", "or" to "|", "xor" to "^",
                "shl" to "<<", "shr" to ">>>", "sar" to ">>", "idiv" to "/", "irem" to "%")
            return when (op) {
                "truncate" -> listOf("(int) (", values[0], ")")
                "signedWiden" -> listOf("(long) (int) (", values[0], ")")
                "unsignedWiden" -> listOf("((long) (int) (", values[0], ") & 0xffffffffL)")
                "neg", "not" -> listOf("(int) (", if (op == "neg") "-" else "~", "(int) (", values[0], "))")
                "inc", "dec" -> listOf("(int) ((int) (", values[0], if (op == "inc") ") + 1)" else ") - 1)")
                "narrowByte" -> listOf("((int) (byte) (", values[0], "))")
                "narrowShort" -> listOf("((int) (short) (", values[0], "))")
                "narrowChar" -> listOf("((int) (char) (", values[0], "))")
                "narrowUbyte" -> listOf("((int) (", values[0], ") & 0xff)")
                else -> listOf("($type) (($type) (", values[0], ") ", symbols.getValue(op), " ($type) (", values[1], "))")
            }
        }
        // flagSelect:<cc>:<比较宽度>:<cmp|test>，参数为 [左, 右, 条件成立时的值, 不成立时的值]。
        // 条件照搬 x86 条件码的定义：cmp 比较 左-右，test 比较 左&右 与 0。
        if (operation.startsWith("flagSelect:") || operation.startsWith("flagSelectRef:")) {
            val fields = operation.split(':')
            val cc = fields[1]
            val t = if (fields[2] == "4") "int" else "long"
            val box = if (t == "int") "Integer" else "Long"
            val test = fields[3] == "test"
            val left = listOf("($t) (", values[0], ")")
            val right = listOf("($t) (", values[1], ")")
            val subject = if (test) listOf("(") + left + listOf(" & ") + right + listOf(")") else null
            val condition: List<Any> = if (subject != null) when (cc) {
                "e" -> subject + " == 0"; "ne" -> subject + " != 0"
                "l", "s" -> subject + " < 0"; "ge", "ns" -> subject + " >= 0"
                "le" -> subject + " <= 0"; "g" -> subject + " > 0"
                "be" -> subject + " == 0"; "a" -> subject + " != 0"
                "b" -> listOf("false"); "ae" -> listOf("true")
                else -> error(cc)
            } else when (cc) {
                "e", "ne", "l", "le", "g", "ge" -> left + listOf(" " + mapOf("e" to "==", "ne" to "!=", "l" to "<", "le" to "<=", "g" to ">", "ge" to ">=").getValue(cc) + " ") + right
                "b", "be", "a", "ae" -> listOf("$box.compareUnsigned(") + left + listOf(", ") + right +
                    listOf(") " + mapOf("b" to "<", "be" to "<=", "a" to ">", "ae" to ">=").getValue(cc) + " 0")
                "s", "ns" -> listOf("($t) (") + left + listOf(" - ") + right + listOf(if (cc == "s") ") < 0" else ") >= 0")
                else -> error(cc)
            }
            if (operation.startsWith("flagSelectRef:")) return listOf("(") + condition + listOf(" ? ", values[2], " : ", values[3], ")")
            return listOf("(") + condition + listOf(" ? ($type) (", values[2], ") : ($type) (", values[3], "))")
        }
        if (operation.startsWith("integerSelect:")) {
            val predicate = operation.removePrefix("integerSelect:")
            val unsigned = predicate in setOf("a", "ae", "b", "be")
            val symbol = when (predicate) { "l", "b" -> "<"; "le", "be" -> "<="; "g", "a" -> ">"; "ge", "ae" -> ">="; else -> error(predicate) }
            val comparison = if (unsigned) listOf("Integer.compareUnsigned((int) (", values[0], "), (int) (", values[1], ")) $symbol 0")
                else listOf("(int) (", values[0], ") $symbol (int) (", values[1], ")")
            return listOf("(") + comparison + listOf(" ? (int) (", values[2], ") : (int) (", values[3], "))")
        }
        val a = values[0]
        return when (operation) {
            "cast" -> cast(a, type)
            "nonZero" -> listOf("(($type) (", a, ") != 0)")
            "narrow:byte" -> listOf("((int) (byte) (", a, "))")
            "narrow:short" -> listOf("((int) (short) (", a, "))")
            "narrow:char" -> listOf("((int) (char) (", a, "))")
            "narrow:ubyte" -> listOf("((int) (", a, ") & 0xff)")
            "charCast" -> listOf("((char) (", a, "))")
            "arrayLength" -> listOf("(", a, ").length")
            "negate" -> listOf("($type) (-($type) (", a, "))")
            "selectEqual", "selectNotEqual" -> listOf("(($type) (", a, if (operation == "selectEqual") ") == ($type) (" else ") != ($type) (", values[1], ") ? ($type) (", values[2], ") : ($type) (", values[3], "))")
            "selectLess" -> listOf("(($type) (", a, ") < ($type) (", values[1], ") ? ($type) (", values[2], ") : ($type) (", values[3], "))")
            "add" -> listOf("($type) (($type) (", a, ") + ($type) (", values[1], "))")
            "multiply" -> listOf("($type) ((", "($type) (", a, ")) * (", "($type) (", values[1], ")))")
            "signedHigh", "unsignedHigh" -> if (bytes == 8) {
                listOf(if (operation == "signedHigh") "Math.multiplyHigh((long) (" else "Math.unsignedMultiplyHigh((long) (",
                    a, "), (long) (", values[1], "))")
            } else if (operation == "signedHigh") {
                listOf("(int) (((long) (int) (", a, ") * (long) (int) (", values[1], ")) >> 32)")
            } else {
                listOf("(int) ((((long) (", a, ") & 0xffffffffL) * ((long) (", values[1], ") & 0xffffffffL)) >>> 32)")
            }
            else -> if (operation.startsWith("getter:") && operation.removePrefix("getter:").matches(Regex("[A-Za-z_$][A-Za-z0-9_$]*"))) {
                listOf("(", a, ").", operation.removePrefix("getter:"), "()")
            } else error("Unknown scalar operation: $operation")
        }
    }
    override fun toString(): String = parts(arguments.map { it ?: "null" }).joinToString("")

    companion object {
        fun contains(value: Any?): Boolean = value is NativeInstanceField || value is NativeScalarOperation || value is NativeScalarLocal || value is NativeArrayCreation ||
            (value is Expression && value.items.any(::contains))
    }
}

/** An explicit scalar temporary, never a heap field or machine register. */
 data class NativeScalarLocal(val name: String, val type: String) {
    override fun toString(): String = name
}

/** A typed read from a natively proved instance layout. */
data class NativeInstanceField(val name: String, val type: String) {
    override fun toString(): String = "this.$name"
}
