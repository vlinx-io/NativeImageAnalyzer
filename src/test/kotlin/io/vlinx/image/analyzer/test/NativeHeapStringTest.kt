package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.binfile.NativeHeapString
import org.junit.jupiter.api.Test
import java.nio.ByteBuffer
import java.nio.ByteOrder
import kotlin.test.*
class NativeHeapStringTest {
    private fun data(length: Int = 2, pointer: Int = 36) = ByteArray(128).also {
        ByteBuffer.wrap(it).order(ByteOrder.LITTLE_ENDIAN).putInt(4,pointer).putInt(36,length)
        it[40]='H'.code.toByte();it[41]='i'.code.toByte()
    }
    @Test fun decodedHeapCoordinatesAndEmptyStringsAreReadExactly() {
        val data=data()
        assertEquals("Hi",NativeHeapString.read(256,256,128) { at,n -> data.copyOfRange((at-256).toInt(),(at-256).toInt()+n) })
        val empty=data(0)
        assertEquals("",NativeHeapString.read(256,256,128) { at,n -> empty.copyOfRange((at-256).toInt(),(at-256).toInt()+n) })
    }
    @Test fun invalidLengthsAndPointersNeverTriggerAnUnboundedCopy() {
        for (data in listOf(data(-1),data(Int.MAX_VALUE),data(100),data(pointer=-1))) {
            val reads=mutableListOf<Int>()
            assertNull(NativeHeapString.read(256,256,128) { at,n ->
                reads.add(n);data.copyOfRange((at-256).toInt(),(at-256).toInt()+n)
            })
            assertTrue(reads.all { it == 4 })
        }
    }
    @Test fun truncatedHeadersAndClassNameLimitsFailClosed() {
        assertNull(NativeHeapString.read(256,256,128) { _,_ -> byteArrayOf(0,0,0) })
        val data=data()
        assertNull(NativeHeapString.read(256,256,128,1) { at,n -> data.copyOfRange((at-256).toInt(),(at-256).toInt()+n) })
        assertNull(NativeHeapString.read(-1,256,128) { _,_ -> error("invalid read") })
        assertNull(NativeHeapString.read(Long.MAX_VALUE,0,Long.MAX_VALUE) { _,_ -> error("invalid read") })
    }
}
