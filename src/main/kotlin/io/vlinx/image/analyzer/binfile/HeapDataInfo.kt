package io.vlinx.image.analyzer.binfile


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-14
 * @version 1.0.0
 */

class HeapDataInfo(val offset: Long, val type: HeapDataInfo.Type, val value: Any) {

    enum class Type {
        BOOLEAN,
        BYTE,
        SHORT,
        INT,
        LONG,
        FLOAT,
        DOUBLE,
        REFERENCE,
    }

    override fun toString(): String {
        return "ObjectInfo(offset=0x${offset.toString(16)}, type=$type, value=$value)"
    }

}