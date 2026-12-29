package io.vlinx.image.analyzer.core

/** The annotation payload uses big-endian fixed-width values, unlike the
 * surrounding packed reflection records. No executable is identified here. */
internal object ReflectionAnnotationEncoding {
    fun annotations(data: ByteArray, blob: ReflectionMethodEncoding.Blob?, classes: List<String>, strings: List<String>,
                    kind: (String) -> Int?): List<String>? =
        decode(data, blob, classes, strings, strings, kind) { annotations() }

    fun annotations(data: ByteArray, blob: ReflectionMethodEncoding.Blob?, classes: List<String>, strings: List<String>,
                    kind: (String) -> Int?, otherStrings: List<String>): List<String>? =
        decode(data, blob, classes, strings, otherStrings, kind) { annotations() }

    fun parameters(data: ByteArray, blob: ReflectionMethodEncoding.Blob?, count: Int,
                   classes: List<String>, strings: List<String>, kind: (String) -> Int?): List<List<String>>? =
        parameters(data, blob, count, classes, strings, kind, strings)

    fun parameters(data: ByteArray, blob: ReflectionMethodEncoding.Blob?, count: Int,
                   classes: List<String>, strings: List<String>, kind: (String) -> Int?,
                   otherStrings: List<String>): List<List<String>>? {
        if (blob == null) return List(count) { emptyList() }
        return decode(data, blob, classes, strings, otherStrings, kind) {
            require(u1() == count)
            List(count) { annotations() }
        }
    }

    fun elementValue(data: ByteArray, blob: ReflectionMethodEncoding.Blob, classes: List<String>, strings: List<String>,
                     kind: (String) -> Int?): String? =
        decode(data, blob, classes, strings, strings, kind) { value(0) }

    fun elementValue(data: ByteArray, blob: ReflectionMethodEncoding.Blob, classes: List<String>, strings: List<String>,
                     kind: (String) -> Int?, otherStrings: List<String>): String? =
        decode(data, blob, classes, strings, otherStrings, kind) { value(0) }

    private fun <T> decode(data: ByteArray, blob: ReflectionMethodEncoding.Blob?, classes: List<String>, strings: List<String>,
                           otherStrings: List<String>, kind: (String) -> Int?, body: Reader.() -> T): T? = try {
        val bytes = if (blob == null) byteArrayOf(0, 0) else {
            require(blob.offset >= 0 && blob.size >= 0 && blob.offset <= data.size - blob.size)
            data.copyOfRange(blob.offset, blob.offset + blob.size)
        }
        val r = Reader(bytes, classes, strings, otherStrings, kind)
        r.body().also { require(r.at == bytes.size) }
    } catch (_: IllegalArgumentException) { null }

    private class Reader(val data: ByteArray, val classes: List<String>, val strings: List<String>,
                         val otherStrings: List<String>, val kind: (String) -> Int?) {
        var at = 0
        var budget = 65536
        fun u1(): Int { require(at < data.size); return data[at++].toInt() and 255 }
        private fun u2() = (u1() shl 8) or u1()
        private fun i4() = (u2() shl 16) or u2()
        private fun i8() = (i4().toLong() shl 32) or (i4().toLong() and 0xffffffffL)
        private fun text(table: List<String>): String {
            val i = i4(); require(i in table.indices); return table[i]
        }
        private fun nominal(): String = text(classes).also { require(typeName(it)) }
        fun annotations(depth: Int = 0): List<String> {
            val seen = hashSetOf<String>()
            return List(u2()) { annotation(depth).also { require(seen.add(it.first)) }.second }
        }
        private fun annotation(depth: Int): Pair<String, String> {
            require(depth < 32 && --budget >= 0)
            val type = nominal(); require(kind(type)?.and(0x2000) != 0 && kind(type) != null)
            val seen = hashSetOf<String>()
            val members = List(u2()) {
                val name = text(strings); require(identifier(name) && seen.add(name))
                "$name = ${value(depth + 1)}"
            }
            return type to "@$type${if (members.isEmpty()) "" else members.joinToString(", ", "(", ")") }"
        }
        fun value(depth: Int): String {
            require(depth < 32 && --budget >= 0)
            return when (u1().toChar()) {
                '@' -> annotation(depth + 1).second
                's' -> quote(text(otherStrings), '"')
                'c' -> classLiteral(text(classes))
                'e' -> {
                    val type = nominal(); require(kind(type)?.and(0x4000) != 0 && kind(type) != null)
                    val name = text(strings); require(identifier(name)); "$type.$name"
                }
                '[' -> List(u2()) { value(depth + 1) }.joinToString(", ", "{", "}")
                'B' -> "(byte) ${u1().toByte()}"
                'C' -> quote(u2().toChar().toString(), '\'')
                'S' -> "(short) ${u2().toShort()}"
                'I' -> i4().toString()
                'J' -> "${i8()}L"
                'Z' -> u1().also { require(it in 0..1) }.let { if (it == 0) "false" else "true" }
                'F' -> java.lang.Float.intBitsToFloat(i4()).let {
                    when { it.isNaN() -> "(0.0f / 0.0f)"; it == Float.POSITIVE_INFINITY -> "(1.0f / 0.0f)"
                        it == Float.NEGATIVE_INFINITY -> "(-1.0f / 0.0f)"; else -> "${it}f" }
                }
                'D' -> java.lang.Double.longBitsToDouble(i8()).let {
                    when { it.isNaN() -> "(0.0d / 0.0d)"; it == Double.POSITIVE_INFINITY -> "(1.0d / 0.0d)"
                        it == Double.NEGATIVE_INFINITY -> "(-1.0d / 0.0d)"; else -> "${it}d" }
                }
                else -> throw IllegalArgumentException("unsupported annotation value or exception proxy")
            }
        }
    }

    private val keywords = setOf("abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class",
        "const", "continue", "default", "do", "double", "else", "enum", "extends", "final", "finally", "float", "for",
        "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native", "new", "package",
        "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch", "synchronized",
        "this", "throw", "throws", "transient", "try", "void", "volatile", "while", "true", "false", "null", "_")
    private fun identifier(s: String) = s.isNotEmpty() && s !in keywords && Character.isJavaIdentifierStart(s[0]) &&
        s.all { Character.isJavaIdentifierPart(it) && !Character.isIdentifierIgnorable(it) }
    // A binary '$' is ambiguous without InnerClasses evidence. Do not turn it
    // into either a nested source name or a fabricated top-level declaration.
    private fun typeName(s: String) = '$' !in s && s.split('.').all(::identifier)
    private fun classLiteral(binaryName: String): String {
        val type = if (binaryName.startsWith("[")) io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(binaryName) else binaryName
        var element = type
        while (element.endsWith("[]")) element = element.dropLast(2)
        require(element in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double", "void") || typeName(element))
        require(element != "void" || type == "void")
        return "$type.class"
    }
    private fun quote(text: String, delimiter: Char): String = buildString {
        append(delimiter)
        for (c in text) when (c) {
            '\\' -> append("\\\\")
            delimiter -> append('\\').append(c)
            '\n' -> append("\\n")
            '\r' -> append("\\r")
            '\t' -> append("\\t")
            '\b' -> append("\\b")
            '\u000c' -> append("\\f")
            else -> if (c.code < 32 || c.code in 127..255) append('\\').append(c.code.toString(8).padStart(3, '0'))
                else if (c.isSurrogate()) append("\\u").append(c.code.toString(16).padStart(4, '0')) else append(c)
        }
        append(delimiter)
    }
}
