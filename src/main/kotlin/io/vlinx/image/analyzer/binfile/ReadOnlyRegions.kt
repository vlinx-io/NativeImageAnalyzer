package io.vlinx.image.analyzer.binfile

/** File-backed mappings whose loader permissions prove a load is immutable. */
class ReadOnlyRegions {
    private data class Region(val start: Long, val end: Long, val readOnly: Boolean)
    private val regions = ArrayList<Region>()

    fun add(start: Long, size: Long, readOnly: Boolean) {
        if (start < 0 || size <= 0 || start > Long.MAX_VALUE - size) return
        regions.add(Region(start, start + size, readOnly))
    }

    fun contains(address: Long, width: Int): Boolean {
        if (address < 0 || width <= 0 || address > Long.MAX_VALUE - width) return false
        val end = address + width
        return regions.any { it.readOnly && address >= it.start && end <= it.end } &&
            regions.none { !it.readOnly && address < it.end && end > it.start }
    }
}
