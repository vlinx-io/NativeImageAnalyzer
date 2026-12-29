package io.vlinx.image.analyzer.binfile

import java.nio.ByteBuffer
import java.nio.ByteOrder

/** Resolve only slots actually present in a Mach-O chained-fixup list.
 * Formats: Apple's mach-o/fixup-chains.h, DYLD_CHAINED_PTR_64[_OFFSET]. */
internal class MachOChainedPointers(private val bytes: ByteArray) {
    private val data = ByteBuffer.wrap(bytes).order(ByteOrder.LITTLE_ENDIAN)
    val isMachO: Boolean get() = bytes.size >= 4 && u32(0) == 0xfeedfacfL
    private fun u16(at: Long) = data.getShort(index(at, 2)).toInt() and 0xffff
    private fun u32(at: Long) = data.getInt(index(at, 4)).toLong() and 0xffffffffL
    private fun u64(at: Long) = data.getLong(index(at, 8))
    private fun index(at: Long, size: Int): Int {
        require(at >= 0 && at <= bytes.size.toLong() - size)
        return at.toInt()
    }
    private data class Segment(val address: Long, val memorySize: Long, val offset: Long, val fileSize: Long)

    private val table: Map<Long, Long> by lazy { runCatching { buildTable() }.getOrDefault(emptyMap()) }

    fun resolve(imageOffset: Long): Long? = if (imageOffset < 0) null else table[imageOffset]

    private fun buildTable(): Map<Long, Long> {
        if (u32(0) != 0xfeedfacfL) return emptyMap()
        val commands = u32(16); val commandEnd = 32 + u32(20)
        if (commands > 4096 || commandEnd > bytes.size) return emptyMap()
        val segments = arrayListOf<Segment>(); var fixup: Long? = null; var fixupSize = 0L; var at = 32L
        repeat(commands.toInt()) {
            if (at + 8 > commandEnd) return emptyMap()
            val kind = u32(at); val size = u32(at + 4)
            if (size < 8 || at + size > commandEnd) return emptyMap()
            if (kind == 0x19L) {
                if (size < 72) return emptyMap()
                val segment = Segment(u64(at + 24), u64(at + 32), u64(at + 40), u64(at + 48))
                if (segment.address < 0 || segment.memorySize < 0 || segment.offset < 0 || segment.fileSize < 0 ||
                    segment.offset > bytes.size.toLong() - segment.fileSize) return emptyMap()
                segments.add(segment)
            }
            if (kind == 0x80000034L) {
                if (size < 16 || fixup != null) return emptyMap()
                fixup = u32(at + 8); fixupSize = u32(at + 12)
            }
            at += size
        }
        val base = segments.singleOrNull { it.offset == 0L && it.fileSize > 0 }?.address ?: return emptyMap()
        val fix = fixup ?: return emptyMap()
        if (fixupSize < 28 || fix > bytes.size.toLong() - fixupSize || u32(fix) != 0L) return emptyMap()
        val starts = fix + u32(fix + 4)
        if (starts < fix || starts + 4 > fix + fixupSize) return emptyMap()
        val count = u32(starts)
        if (count > segments.size || starts + 4 + count * 4 > fix + fixupSize) return emptyMap()
        val out = HashMap<Long, Long>(4096)
        for (n in 0 until count.toInt()) {
            val segment = segments[n]
            val offset = u32(starts + 4 + 4L * n)
            if (offset == 0L) continue
            val info = starts + offset
            if (info < starts || info + 22 > fix + fixupSize) continue
            val size = u32(info); val pageSize = u16(info + 4); val format = u16(info + 6)
            if (size < 22 || info + size > fix + fixupSize || pageSize !in setOf(0x1000, 0x4000) || format !in setOf(2, 6)) continue
            val segVmOffset = segment.address - base
            if (u64(info + 8) != segVmOffset) continue
            val pageCount = u16(info + 20)
            if (22 + pageCount * 2 > size) continue
            for (page in 0 until pageCount) {
                val first = u16(info + 22 + 2 * page)
                // Skip empty pages (0xFFFF) and multiple-start overflow pages (bit 15 set).
                if (first and 0x8000 != 0) continue
                var position = first.toLong()
                val pageFileOff = segment.offset + page.toLong() * pageSize
                val pageImgOff = segVmOffset + page.toLong() * pageSize
                while (position <= pageSize - 8 && pageFileOff + position <= segment.offset + segment.fileSize - 8) {
                    val raw = u64(pageFileOff + position)
                    if (raw >= 0 && (raw ushr 44) and 0x7fL == 0L) {
                        val low = raw and 0xfffffffffL
                        val high = ((raw ushr 36) and 0xffL) shl 56
                        val target = if (format == 6) runCatching { Math.addExact(base, low or high) }.getOrNull() else (low or high)
                        if (target != null) out[pageImgOff + position] = target
                    }
                    val next = (raw ushr 51) and 0xfffL
                    if (next == 0L) break
                    position += next * 4
                }
            }
        }
        return out
    }
}
