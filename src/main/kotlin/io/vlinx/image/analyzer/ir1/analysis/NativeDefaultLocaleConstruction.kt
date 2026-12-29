package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** Recover a default-locale constructor from its inline constructor frame and
 * bootstrap body: zero fields, Locale.getDefault(category), private initializer.
 * No application class is loaded and no constructor name/offset is guessed. */
internal object NativeDefaultLocaleConstruction {
    fun prepare(method: Method) {
        val binary = method.binaryFile
        val mapping = binary.svmMapping()
        val possible = (0 until method.getAsmInsnsSize()).mapNotNull { index ->
            val i = method.getAsmInsnByIndex(index) ?: return@mapNotNull null
            if (i.mnemonic != "call") return@mapNotNull null
            val target = NativeValueFlow.number(i.opStr)?.let(mapping::getMethodInfo) ?: return@mapNotNull null
            val constructor = mapping.getInlineStack(i.address + i.size).orEmpty().singleOrNull {
                it.className == target.className && it.methodName == "<init>"
            } ?: return@mapNotNull null
            val shape = PlatformMethodLines.methods(target.className).filter {
                it.name == "<init>" && constructor.sourceLineNumber in it.lines
            }.singleOrNull() ?: return@mapNotNull null
            if (!shape.isPublic || shape.descriptor != "()V") return@mapNotNull null
            val body = PlatformBytecode.methods(target.className).singleOrNull {
                it.name == "<init>" && it.descriptor == shape.descriptor
            }?.instructions ?: return@mapNotNull null
            if (body.size < 8 || body.take(2).map { it.opcode } != listOf(42,183) ||
                body[1].member != PlatformBytecode.Member("java.lang.Object","<init>","()V")) return@mapNotNull null
            val tail = body.takeLast(5)
            if (tail.map { it.opcode } != listOf(42,178,184,182,177)) return@mapNotNull null
            if (tail[1].member?.owner != "java.util.Locale\$Category" || tail[1].member?.descriptor != "Ljava/util/Locale\$Category;" ||
                tail[2].member != PlatformBytecode.Member("java.util.Locale","getDefault","(Ljava/util/Locale\$Category;)Ljava/util/Locale;") ||
                tail[3].member != PlatformBytecode.Member(target.className,target.methodName,"(Ljava/util/Locale;)V")) return@mapNotNull null
            val initializers = body.drop(2).dropLast(5)
            if (initializers.size % 3 != 0 || initializers.chunked(3).any { group ->
                group[0].opcode != 42 || group[1].opcode !in setOf(1,3) || group[2].opcode != 181 ||
                    group[2].member?.owner != target.className
            }) return@mapNotNull null
            Triple(i.address, i.size.toLong(), target.className)
        }
        if (possible.isEmpty()) return
        val flow = NativeStaticInitialization.graph(method) ?: return
        val arrays = NativeVarargsAnalysis(method)
        for ((address, size, owner) in possible) {
            val objectInfo = arrays.allocationAt(address,"rdi") ?: continue
            if (objectInfo.className != owner || owner.startsWith("[")) continue
            val start = objectInfo.births.minOrNull() ?: continue
            if (!NativePrivateConstruction.prove(flow, start, address, listOf(objectInfo.pointer), { false })) continue
            val writes = flow.region(objectInfo.births, address).mapNotNull { at ->
                val instruction = flow.instructions.getValue(at)
                val memory = instruction.args.firstOrNull()?.let(NativeValueFlow::memory) ?: return@mapNotNull null
                if (instruction.op != "mov" || memory.offset == 0L || memory.index != null ||
                    flow.pointer(at, NativeValueFlow.Location.Register(memory.base))?.origins?.all { it in objectInfo.pointer.origins } != true) return@mapNotNull null
                instruction
            }
            if (writes.any { i -> (NativeValueFlow.number(i.args.last()) ?: NativeWordConstant.value(flow,i.address,i.args.last())) != 0L }) continue
            val locale = flow.pointer(address,NativeValueFlow.Location.Register("rsi"))?.origins?.singleOrNull()
                as? NativeValueFlow.Origin.ImageObject ?: continue
            if (binary.heapObjectClassName(locale.offset) != "java.util.Locale") continue
            method.nativeApiCalls[address] = NativeApiCall("$owner.<init>","void",listOf("rdi"),address+size)
        }
    }
}
