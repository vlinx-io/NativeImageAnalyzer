package io.vlinx.image.analyzer.core

/** Guessed pieces preserve bytes only; they do not establish field layout.
 * A narrow known field can leave a 1–3 byte tail in a vector store. */
internal object ConstantStoreChunks {
    fun unknownWidth(offset: Long, remaining: Int): Int {
        require(remaining > 0)
        return when {
            offset % 8 == 0L && remaining >= 8 -> 8
            remaining >= 4 -> 4
            remaining >= 2 -> 2
            else -> 1
        }
    }
}
