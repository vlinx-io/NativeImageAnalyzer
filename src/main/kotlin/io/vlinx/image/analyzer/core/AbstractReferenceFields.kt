package io.vlinx.image.analyzer.core

/** Bounds for a witnessed reference read through an abstract class. This is
 * only a storage contract: it supplies neither a field name nor a value type.
 * The caller must independently prove a compressed decode and positive hub
 * test of the loaded value. Mere allocation sizes are not field evidence. */
internal object AbstractReferenceFields {
    fun bounded(abstractClass: Boolean, interfaceClass: Boolean, offset: Long, width: Int,
                concreteFixedSizes: Collection<Int>): Boolean =
        abstractClass && !interfaceClass && width == 4 && offset >= 4 && offset % 4 == 0L &&
            concreteFixedSizes.isNotEmpty() && concreteFixedSizes.all { offset <= it.toLong() - width }
}
