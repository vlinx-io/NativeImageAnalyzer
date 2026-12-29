package io.vlinx.image.analyzer.core

/** Graal's packed reflection records. Layout discovery and native target
 * binding are separate proofs; decoding a record alone proves no executable. */
internal object ReflectionMethodEncoding {
    data class Blob(val offset: Int, val size: Int)
    data class Method(val modifiers: Int, val complete: Boolean, val name: String?,
                      val parameters: List<String>, val returnType: String?,
                      val accessor: Int?, val heapObject: Int?,
                      val annotations: Blob?, val parameterAnnotations: Blob?,
                      val genericSignature: String? = null,
                      val parameterNames: List<String?>? = null,
                      val annotationDefault: Blob? = null)

    /** A standalone byte-array record, such as DynamicHub's class annotations. */
    fun blob(data: ByteArray, start: Int): Blob? = try { Reader(data, start).blob() }
        catch (_: IllegalArgumentException) { null }

    fun methods(data: ByteArray, start: Int, classes: List<String>, strings: List<String>,
                annotationClass: Boolean,
                otherStrings: List<String> = strings,
                hasConditions: Boolean = false,
                signedArrayCounts: Boolean = hasConditions): List<Method>? = try {
        val r = Reader(data, start)
        fun arrCount(max: Int): Int = if (signedArrayCounts) r.signedCount(max) else r.count(max)
        fun arrTypes(table: List<String>): List<String> = List(arrCount(255)) { r.text(table).also { require(!it.isNullOrEmpty()) }!! }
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
                Method(flags and 0xffff, complete, null, emptyList(), null, null,
                    r.index().also { require(it >= 0) }, null, null)
            } else {
                val name = r.text(strings).also { require(!it.isNullOrEmpty()) }
                val nominal = complete || hiding || negative
                val params = arrTypes(if (nominal) classes else otherStrings)
                val result = if (complete || hiding) r.text(classes).also { require(!it.isNullOrEmpty()) } else null
                var annotations: Blob? = null
                var parameterAnnotations: Blob? = null
                var annotationDefault: Blob? = null
                var genericSignature: String? = null
                var parameterNames: List<String?>? = null
                val accessor = if (complete) {
                    arrTypes(classes) // declared exceptions
                    genericSignature = r.text(otherStrings) // generic signature
                    annotations = r.blob()
                    parameterAnnotations = r.blob()
                    if (annotationClass) annotationDefault = r.blob() // annotation default
                    r.blob() // type annotations
                    val rpBlob = r.blob() // reflective parameter names and flags
                    if (rpBlob != null && rpBlob.size > 0) {
                        parameterNames = try {
                            val pr = Reader(data, rpBlob.offset)
                            val count = if (signedArrayCounts) pr.signedCount(255) else pr.count(255)
                            val names = List(count) {
                                val nm = pr.text(otherStrings)
                                pr.integer() // parameter modifiers
                                nm
                            }
                            if (pr.at == rpBlob.offset + rpBlob.size) names else null
                        } catch (_: IllegalArgumentException) { null }
                    }
                    r.index()
                } else null
                Method(flags and 0xffff, complete, name, params, result, accessor,
                    null, annotations, parameterAnnotations, genericSignature, parameterNames, annotationDefault)
            }
        }
    } catch (_: IllegalArgumentException) { null }

    internal class Reader(val data: ByteArray, var at: Int) {
        init { require(at in data.indices) }

        fun byte(): Int { require(at in data.indices); return data[at++].toInt() and 255 }

        private fun unsigned(): ULong {
            var value = 0uL
            for (i in 0..10) {
                require(at in data.indices)
                val byte = data[at++].toUByte().toULong()
                require(i < 10 || byte <= 15uL)
                val part = byte shl (6 * i)
                require(part <= ULong.MAX_VALUE - value)
                value += part
                if (byte < 192uL || i == 10) return value
            }
            throw IllegalArgumentException("packed integer")
        }

        fun integer(): Int {
            // putUV accepts a long: negative int flags and NO_DATA are sign
            // extended by the encoder. Do not reject them as unsigned overflow.
            val raw = unsigned().toLong()
            require(raw == raw.toInt().toLong())
            return raw.toInt()
        }

        fun signedInteger(): Int {
            val raw = unsigned()
            val value = (raw shr 1).toLong() xor -(raw and 1uL).toLong()
            require(value in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong())
            return value.toInt()
        }

        fun index(): Int = signedInteger().also { require(it >= -1) }

        fun count(maximum: Int): Int = integer().also { require(it in 0..maximum && it <= data.size - at) }
        fun signedCount(maximum: Int): Int = signedInteger().also { require(it in 0..maximum && it <= data.size - at) }
        fun text(table: List<String>): String? {
            val index = index()
            if (index == -1) return null
            require(index in table.indices)
            return table[index]
        }
        fun types(table: List<String>) = List(count(255)) { text(table).also { require(!it.isNullOrEmpty()) }!! }
        fun blob(): Blob? {
            val size = integer()
            if (size == -1) return null
            require(size in 0..data.size - at)
            return Blob(at, size).also { at += size }
        }
    }
}
