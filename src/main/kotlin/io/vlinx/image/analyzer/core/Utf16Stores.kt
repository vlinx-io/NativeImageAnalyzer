package io.vlinx.image.analyzer.core

/** Complete, ordered UTF-16 code-unit writes to a private fresh byte buffer. */
internal object Utf16Stores {
    data class Write(val offset: Long, val width: Int, val value: Expr)

    // The caller proves one basic block and no observation of intermediate bytes.
    // A repeated initialization write is then replaced by the last write to that unit.
    fun units(byteLength: Int, writes: List<Write>): List<Expr>? {
        if (byteLength !in 2..64 || byteLength % 2 != 0) return null
        val units = arrayOfNulls<Expr>(byteLength / 2)
        for (write in writes) {
            if (write.width != 2 || write.offset < 0 || write.offset % 2 != 0L || write.offset > byteLength - 2L)
                return null
            units[(write.offset / 2).toInt()] = write.value
        }
        return if (units.all { it != null }) units.map { it!! } else null
    }
}
