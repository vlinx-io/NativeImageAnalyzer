package io.vlinx.image.analyzer.binfile


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-14
 * @version 1.0.0
 */

class Heap {

    val objects = LinkedHashMap<Long, HeapDataInfo>()

    fun addObject(offset: Long, obj: HeapDataInfo) {
        objects[offset] = obj
    }

    fun getObject(offset: Long): HeapDataInfo? {
        return objects[offset]
    }

}