package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.core.ReflectionMethodEncoding.Blob

/**
 * Decodes GraalVM constructor reflection metadata from `ReflectionMetadataEncoding`
 * without executing image code. Complete records carry declared parameter types,
 * modifiers, annotations, parameter annotations, and reflect parameter names.
 */
internal object ReflectionConstructorEncoding {
    private const val COMPLETE_FLAG_MASK = Int.MIN_VALUE
    private const val IN_HEAP_FLAG_MASK = 1 shl 30
    private const val HIDING_FLAG_MASK = 1 shl 29
    private const val NEGATIVE_FLAG_MASK = 1 shl 28
    private const val KNOWN_FLAGS_MASK =
        COMPLETE_FLAG_MASK or IN_HEAP_FLAG_MASK or HIDING_FLAG_MASK or NEGATIVE_FLAG_MASK
    private const val RESERVED_FLAGS_MASK = 0x0fff0000
    private const val NO_DATA = -1

    data class ReflectParameter(val name: String?, val modifiers: Int)

    data class Record(
        val complete: Boolean,
        val modifiers: Int,
        val parameters: List<String>?,
        val exceptions: List<String>? = null,
        val signature: String? = null,
        val annotations: Blob? = null,
        val parameterAnnotations: Blob? = null,
        val typeAnnotations: Blob? = null,
        val reflectParameters: List<ReflectParameter>? = null,
        val accessor: Int? = null,
        val heapObject: Int? = null
    )

    private class Cursor(val data: ByteArray, start: Int, val limit: Int = data.size) {
        var pos = start

        fun readUVLong(): Long? {
            var sum = 0L
            var shift = 0
            for (i in 0 until 11) {
                if (pos >= limit) return null
                val b = data[pos++].toInt() and 0xff
                if (i == 10 && b > 15) return null
                val term = b.toLong() shl shift
                if (shift > 0 && (term ushr shift) != b.toLong()) return null
                sum += term
                if (b < 192) return sum
                shift += 6
            }
            return null
        }

        fun readUV(): Int? {
            val v = readUVLong() ?: return null
            val hi = v ushr 32
            return if (hi == 0L || hi == 0xffffffffL) v.toInt() else null
        }

        fun readUVNonNegInt(max: Int): Int? {
            val v = readUVLong() ?: return null
            return if (v in 0L..max.toLong()) v.toInt() else null
        }

        fun readSV(): Int? {
            val u = readUVLong() ?: return null
            val hi = u ushr 32
            if (hi != 0L && hi != 0xffffffffL) return null
            val u32 = u and 0xffffffffL
            val decoded = (u32 ushr 1) xor -(u32 and 1L)
            return if (decoded in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) decoded.toInt() else null
        }

        fun readBlob(): Blob? {
            val len = readUV() ?: return null
            if (len == NO_DATA) return Blob(pos, -1)
            if (len < 0 || pos + len > limit || pos + len < 0) return null
            val off = pos
            pos += len
            return Blob(off, len)
        }
    }

    fun constructors(
        data: ByteArray,
        start: Int,
        classNames: List<String>,
        memberNames: List<String>,
        otherStrings: List<String> = memberNames,
        hasConditions: Boolean = false,
        signedArrayCounts: Boolean = hasConditions
    ): List<Record>? {
        if (start < 0 || start >= data.size || classNames.isEmpty() || memberNames.isEmpty()) return null
        val cur = Cursor(data, start)
        fun readCount(max: Int): Int? = if (signedArrayCounts) cur.readSV()?.takeIf { it in 0..max } else cur.readUVNonNegInt(max)
        val count = readCount(65535) ?: return null
        val records = ArrayList<Record>(count)
        for (i in 0 until count) {
            val mods = cur.readUV() ?: return null
            if ((mods and RESERVED_FLAGS_MASK) != 0) return null
            val complete = (mods and COMPLETE_FLAG_MASK) != 0
            val inHeap = (mods and IN_HEAP_FLAG_MASK) != 0
            val hiding = (mods and HIDING_FLAG_MASK) != 0
            val negative = (mods and NEGATIVE_FLAG_MASK) != 0
            if (hiding && negative) return null
            if (inHeap && (hiding || negative || !complete)) return null
            if (hasConditions) {
                val condCount = readCount(65535) ?: return null
                for (c in 0 until condCount) {
                    cur.readSV() ?: return null
                }
            }
            if (inHeap) {
                val objIdx = cur.readSV() ?: return null
                if (objIdx < 0) return null
                records.add(Record(complete = true, modifiers = mods and KNOWN_FLAGS_MASK.inv(),
                    parameters = null, heapObject = objIdx))
                continue
            }
            if (complete && (hiding || negative)) return null
            val paramCount = readCount(255) ?: return null
            val paramTable = if (complete || hiding || negative) classNames else otherStrings
            val params = ArrayList<String>(paramCount)
            for (p in 0 until paramCount) {
                val idx = cur.readSV() ?: return null
                if (idx !in paramTable.indices) return null
                val name = paramTable[idx]
                if (name.isEmpty()) return null
                params.add(name)
            }
            if (!complete) {
                records.add(Record(complete = false, modifiers = mods and KNOWN_FLAGS_MASK.inv(), parameters = params))
                continue
            }
            val exCount = readCount(65535) ?: return null
            val exceptions = ArrayList<String>(exCount)
            for (e in 0 until exCount) {
                val idx = cur.readSV() ?: return null
                if (idx !in classNames.indices) return null
                val name = classNames[idx]
                if (name.isEmpty()) return null
                exceptions.add(name)
            }
            val sigIdx = cur.readSV() ?: return null
            val signature = if (sigIdx == NO_DATA) null else {
                if (sigIdx !in otherStrings.indices) return null
                otherStrings[sigIdx].takeIf { it.isNotEmpty() }
            }
            val anns = cur.readBlob() ?: return null
            val panns = cur.readBlob() ?: return null
            val tanns = cur.readBlob() ?: return null
            val rparamsBlob = cur.readBlob() ?: return null
            val rparams = if (rparamsBlob.size < 0) null else {
                decodeReflectParameters(data, rparamsBlob, otherStrings, signedArrayCounts) ?: return null
            }
            val accessor = cur.readSV() ?: return null
            if (accessor < NO_DATA) return null
            records.add(Record(
                complete = true,
                modifiers = mods and KNOWN_FLAGS_MASK.inv(),
                parameters = params,
                exceptions = exceptions,
                signature = signature,
                annotations = anns.takeIf { it.size >= 0 },
                parameterAnnotations = panns.takeIf { it.size >= 0 },
                typeAnnotations = tanns.takeIf { it.size >= 0 },
                reflectParameters = rparams,
                accessor = accessor
            ))
        }
        return records
    }

    private fun decodeReflectParameters(data: ByteArray, blob: Blob, strings: List<String>, signedArrayCounts: Boolean = false): List<ReflectParameter>? {
        val cur = Cursor(data, blob.offset, blob.offset + blob.size)
        val count = (if (signedArrayCounts) cur.readSV()?.takeIf { it in 0..255 } else cur.readUVNonNegInt(255)) ?: return null
        val out = ArrayList<ReflectParameter>(count)
        for (i in 0 until count) {
            val nameIdx = cur.readSV() ?: return null
            val name = if (nameIdx == NO_DATA) null else {
                if (nameIdx !in strings.indices) return null
                strings[nameIdx]
            }
            val pMods = cur.readUV() ?: return null
            out.add(ReflectParameter(name, pMods))
        }
        if (cur.pos != cur.limit) return null
        return out
    }
}
