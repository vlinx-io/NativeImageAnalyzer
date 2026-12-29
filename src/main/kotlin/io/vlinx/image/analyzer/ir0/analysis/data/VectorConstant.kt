package io.vlinx.image.analyzer.ir0.analysis.data

/**
 * 从只读段整块读出来的向量常量。
 *
 * GraalVM 在支持 AVX 的机器上会把小数组的常量初始化向量化：常量整块放进 .rodata，
 * 一条 vmovdqu 加载 16 或 32 字节，再一条 vmovdqu 整块写进数组。
 * 这个类只负责原样带着那几十个字节，怎么切分由目标数组的元素类型决定。
 */
class VectorConstant(val bytes: ByteArray) {

    override fun toString(): String = "vec@[${bytes.size}B]"
}
