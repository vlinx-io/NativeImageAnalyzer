package io.vlinx.image.analyzer.core

/** Graal 21 reflection field records. Offsets are data, not a binding until
 * the declaring hub, runtime table reader and native field type agree. */
internal object ReflectionFieldEncoding {
    data class Field(val modifiers: Int, val complete: Boolean, val name: String?, val type: String?,
                     val trustedFinal: Boolean?, val offset: Int?, val deletedReason: String?,
                     val heapObject: Int?, val annotations: ReflectionMethodEncoding.Blob?,
                     val genericSignature: String? = null)

    fun fields(data: ByteArray, start: Int, classes: List<String>, strings: List<String>,
               nullStrings: Set<Int> = emptySet(),
               otherStrings: List<String> = strings,
               nullOtherStrings: Set<Int> = nullStrings,
               hasConditions: Boolean = false,
               signedArrayCounts: Boolean = hasConditions): List<Field>? = try {
        val r = ReflectionMethodEncoding.Reader(data, start)
        fun arrCount(max: Int): Int = if (signedArrayCounts) r.signedCount(max) else r.count(max)
        List(arrCount(65535)) {
            val flags = r.integer()
            val complete = flags and Int.MIN_VALUE != 0
            val inHeap = flags and 0x40000000 != 0
            val hiding = flags and 0x20000000 != 0
            val negative = flags and 0x10000000 != 0
            require(!(complete && hiding) && !(negative && (complete || hiding)))
            require(flags and 0x0fff0000 == 0)
            if (hasConditions) {
                val condCount = arrCount(65535)
                repeat(condCount) { r.index() }
            }
            if (inHeap) {
                require(!hiding && !negative)
                Field(flags and 0xffff, complete, null, null, null, null, null,
                    r.index().also { require(it >= 0) }, null)
            } else {
                val name = r.text(strings).also { require(!it.isNullOrEmpty()) }
                val type = if (complete || hiding) r.text(classes).also { require(!it.isNullOrEmpty()) } else null
                if (complete) {
                    val trustedFinal = r.byte().also { require(it in 0..1) } == 1
                    val genericSig = r.text(otherStrings)?.takeIf { it.isNotEmpty() }
                    val annotations = r.blob()
                    r.blob() // type annotations
                    val offset = r.signedInteger()
                    val deletedIndex = r.index()
                    require(deletedIndex == -1 || deletedIndex in otherStrings.indices)
                    val deletedReason = if (deletedIndex == -1 || deletedIndex in nullOtherStrings) null else otherStrings[deletedIndex]
                    Field(flags and 0xffff, true, name, type, trustedFinal, offset, deletedReason, null, annotations, genericSig)
                } else Field(flags and 0xffff, false, name, type, null, null, null, null, null)
            }
        }
    } catch (_: IllegalArgumentException) { null }

    /** No inferred name, queried-only record or duplicate layout may supply a
     * declaration annotation. Static fields use another storage convention. */
    fun bound(records: List<Field>, offset: Long, type: String, fixedSize: Int): Field? {
        val width = when (type) {
            "boolean", "byte" -> 1
            "char", "short" -> 2
            "int", "float" -> 4
            "long", "double" -> 8
            "void", "?" -> return null
            else -> 4 // compressed reference slot; the declared type must agree below
        }
        if (offset < 4 || offset > fixedSize.toLong() - width || offset % minOf(width, 4) != 0L) return null
        val record = records.filter { it.modifiers and 8 == 0 && it.offset?.toLong() == offset }.distinct().singleOrNull() ?: return null
        if (!record.complete || record.heapObject != null || record.deletedReason != null) return null
        val declared = record.type?.let { if (it.startsWith("["))
            io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(it) else it } ?: return null
        return record.takeIf { declared == type }
    }

    /** A complete declared field can name an otherwise unknown reference slot.
     * The caller must independently prove a compressed reference read and must
     * not use this to override conflicting native stores or nominal uses. */
    fun declaredReference(records: List<Field>, offset: Long, fixedSize: Int): String? {
        val record = records.filter { it.modifiers and 8 == 0 && it.offset?.toLong() == offset }
            .distinct().singleOrNull() ?: return null
        val type = record.type?.let { if (it.startsWith("["))
            io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(it) else it } ?: return null
        if (type.isEmpty() || type in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double", "void", "?")) return null
        return type.takeIf { bound(records, offset, it, fixedSize) != null }
    }

    /** A complete declared primitive field matching the exact native storage width. */
    fun declaredPrimitive(records: List<Field>, offset: Long, width: Int, fixedSize: Int): String? {
        val allowed = when (width) {
            1 -> setOf("boolean", "byte")
            2 -> setOf("char", "short")
            4 -> setOf("int", "float")
            8 -> setOf("long", "double")
            else -> return null
        }
        val record = records.filter { it.modifiers and 8 == 0 && it.offset?.toLong() == offset }
            .distinct().singleOrNull() ?: return null
        val type = record.type?.takeIf { it in allowed } ?: return null
        return type.takeIf { bound(records, offset, it, fixedSize) != null }
    }
}
