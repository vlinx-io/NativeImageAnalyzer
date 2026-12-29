package io.vlinx.image.analyzer.ir1.analysis

/** Corroborate the signed /100 digit-pair steps after strength reduction.
 * Constants are derived from the shift and radix, never from application literals.
 */
internal object NativeDecimalDivision {
    fun hasWidePairStep(flow: NativeValueFlow, region: Set<Long>, radix: Int): Boolean {
        val code = flow.instructions.values.filter { it.address in region && it.op != "nop" }
        return code.indices.any { index ->
            val mul = code[index]
            if (mul.op != "imul" || mul.args.size != 1 || NativeScalarEntry.width(mul.args[0]) != 8) return@any false
            val tail = code.drop(index + 1).take(5)
            if (tail.size != 5) return@any false
            val (add, shift, increment, product, remainder) = tail
            if (add.op != "add" || add.args[0] != "rdx" || shift.op != "sar" || shift.args[0] != "rdx" ||
                increment.op != "inc" || increment.args[0] != "rdx" || product.op != "imul" ||
                product.args.size != 3 || product.args[1] != "rdx" || NativeValueFlow.number(product.args[2]) != radix.toLong() ||
                remainder.op != "sub" || remainder.args[0] != product.args[0] || remainder.args[1] != add.args[1]) return@any false
            val input = NativeValueFlow.register(add.args[1]) ?: return@any false
            if (!NativeScalarFlow(flow).sameBits(mul.address, "rax", add.address, input.name)) return@any false
            val count = NativeValueFlow.number(shift.args.last())?.toInt()?.takeIf { it in 1..62 } ?: return@any false
            val magicReg = NativeValueFlow.register(mul.args[0]) ?: return@any false
            val definition = flow.reaching(mul.address, magicReg).singleOrNull()?.let { flow.instructions[it] } ?: return@any false
            if (definition.op !in setOf("mov", "movabs")) return@any false
            val magic = NativeValueFlow.number(definition.args.last()) ?: return@any false
            val scale = java.math.BigInteger.ONE.shiftLeft(64 + count)
            val expected = scale.add(java.math.BigInteger.valueOf(radix - 1L)).divide(java.math.BigInteger.valueOf(radix.toLong()))
            expected.bitLength() == 64 && expected.toLong() == magic
        }
    }

    fun hasNarrowPairStep(flow: NativeValueFlow, region: Set<Long>, radix: Int): Boolean {
        val code = flow.instructions.values.filter { it.address in region && it.op != "nop" }
        return code.indices.any { index ->
            val extend = code[index]
            if (extend.op != "movsxd" || extend.args.size != 2) return@any false
            val wide = extend.args[0]
            val tail = code.drop(index + 1).take(6)
            if (tail.size != 6) return@any false
            val mul = tail[0]; val shift = tail[1]; val narrow = tail[2]; val increment = tail[3]; val product = tail[4]; val remainder = tail[5]
            if (mul.op != "imul" || mul.args.size != 3 || mul.args[0] != wide || mul.args[1] != wide ||
                shift.op != "sar" || shift.args[0] != wide || narrow.op != "mov" || narrow.args[0] != narrow.args[1] ||
                NativeScalarEntry.width(narrow.args[0]) != 4 || NativeValueFlow.register(narrow.args[0])?.name != wide ||
                increment.op != "inc" || increment.args[0] != narrow.args[0] || product.op != "imul" || product.args.size != 3 ||
                product.args[1] != narrow.args[0] || NativeValueFlow.number(product.args[2]) != radix.toLong() ||
                remainder.op != "sub" || remainder.args[0] != product.args[0] || remainder.args[1] != extend.args[1]) return@any false
            val count = NativeValueFlow.number(shift.args.last())?.toInt()?.takeIf { it in 32..62 } ?: return@any false
            NativeValueFlow.number(mul.args[2]) == ((1L shl count) + radix - 1) / radix
        }
    }
}
