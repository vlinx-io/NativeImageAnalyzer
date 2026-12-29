package io.vlinx.image.analyzer.binfile

/** Validate the complete String -> byte[] range before copying candidate data.
 * The reader takes decoded heap coordinates, including the image heap base. */
internal object NativeHeapString {
    fun read(offset: Long, heapBase: Long, heapSize: Long, maximumBytes: Int = Int.MAX_VALUE,
             bytes: (Long, Int) -> ByteArray): String? {
        fun contains(at: Long, size: Int): Boolean = size >= 0 && at >= heapBase && at <= Long.MAX_VALUE - size &&
            heapSize >= size && at - heapBase <= heapSize - size
        fun word(at: Long): Int? {
            val data = bytes(at, 4)
            if (data.size != 4) return null
            return (data[0].toInt() and 255) or ((data[1].toInt() and 255) shl 8) or
                ((data[2].toInt() and 255) shl 16) or ((data[3].toInt() and 255) shl 24)
        }
        if (!contains(offset, 8)) return null
        val array = (word(offset + 4)?.toLong()?.and(0xffffffffL) ?: return null) * 8
        if (!contains(array, 8)) return null
        val length = word(array + 4) ?: return null
        if (length > maximumBytes || !contains(array + 8, length)) return null
        val data = bytes(array + 8, length)
        if (data.size != length) return null
        return String(data)
    }
}
