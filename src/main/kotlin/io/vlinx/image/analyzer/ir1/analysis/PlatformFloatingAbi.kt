package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.util.ClassNameUtils
import java.util.WeakHashMap

/** Bootstrap descriptors, corroborated by native metadata, supply scalar call arguments. */
internal object PlatformFloatingAbi {
    data class Signature(val arguments: Map<String, String>, val returnType: String, val isStatic: Boolean, val checkedExceptions: Set<String> = emptySet())
    private val cache = WeakHashMap<BinaryFile, MutableMap<Long, Signature?>>()

    fun at(binary: BinaryFile, target: Long): Signature? = synchronized(cache) {
        val entries = cache.getOrPut(binary) { HashMap() }
        if (target in entries) return@synchronized entries[target]
        val result = run {
            val mapping = binary.svmMapping()
            val info = mapping.getMethodInfo(target) ?: return@run null
            val methods = PlatformMethodLines.methods(info.className).filter { it.name == info.methodName }
            PlatformReceiverWrapper.select(binary,target,info.className,info.methodName,methods)?.let { shape ->
                return@run Signature(linkedMapOf("rdi" to info.className),ClassNameUtils.descriptorToType(shape.descriptor.substringAfter(')')),false)
            }
            if (methods.none { signature(info.className, it) != null }) return@run null
            val shape = methods.singleOrNull() ?: run {
                val lines = mapping.getAllInlineContextsForRange(target, mapping.getNextMethodAddr(target)).values
                    .mapNotNull { it.lastOrNull()?.takeIf { frame -> frame.qualifiedName == info.qualifiedName && frame.sourceLineNumber > 0 }?.sourceLineNumber }.toSet()
                PlatformMethodLines.select(methods, info.methodName, lines) ?: run corroborate@ {
                    if (lines.size != 1 || lines.any { it <= 0 }) return@corroborate null
                    val candidate = methods.filter { it.lines.containsAll(lines) }.singleOrNull() ?: return@corroborate null
                    val abi = signature(info.className, candidate) ?: return@corroborate null
                    val boolean = abi.arguments.filterValues { it == "boolean" }
                    if (boolean.isNotEmpty()) {
                        val flow = NativeStaticInitialization.graph(binary, target) ?: return@corroborate null
                        return@corroborate candidate.takeIf { boolean.keys.all { input ->
                            flow.instructions.values.any { call ->
                                if (call.op != "call") return@any false
                                val callee = NativeValueFlow.number(call.args.first())?.let(mapping::getMethodInfo) ?: return@any false
                                val contract = PlatformMethodLines.methods(callee.className).filter { it.name == callee.methodName }.singleOrNull() ?: return@any false
                                val parameters = signature(callee.className, contract.copy(isPublic = true))?.arguments ?: return@any false
                                parameters.any { (operand, type) -> type == "boolean" && NativeScalarEntry.register(flow, call.address,
                                    if (operand in setOf("rdi", "rsi", "rdx", "rcx")) "e" + operand.drop(1) else operand + "d", 4) == input }
                            }
                        } }
                    }
                    val integer = abi.arguments.filterValues { it == "int" || it == "long" }
                    if (integer.size != 1 || abi.arguments.values.any { it in setOf("float", "double") }) return@corroborate null
                    val flow = NativeStaticInitialization.graph(binary, target) ?: return@corroborate null
                    val (location, type) = integer.entries.single()
                    candidate.takeIf { NativeScalarEntry.hasNegation(flow, location, if (type == "int") 4 else 8) }
                }
            } ?: return@run null
            signature(info.className, shape)
        }
        entries[target] = result
        result
    }

    fun signature(owner: String, shape: PlatformMethodLines.Shape): Signature? {
        val descriptor = shape.descriptor
        val types = ArrayList<String>()
        var at = 1
        while (descriptor[at] != ')') {
            val start = at
            while (descriptor[at] == '[') at++
            at = if (descriptor[at] == 'L') descriptor.indexOf(';', at) + 1 else at + 1
            types.add(ClassNameUtils.descriptorToType(descriptor.substring(start, at)))
        }
        // Reference-only contracts still use their established proofs and inference.
        if (types.none { it in setOf("float", "double", "int", "long", "char", "boolean") }) return null
        // Private integral helpers can carry implementation-only arguments (for
        // example constructor tuning values). Do not expose these as public API
        // arguments. Private floating wrappers have their separate lifting proof.
        if (types.none { it in setOf("float", "double") } && !shape.isPublic) return null
        if (!shape.isStatic) types.add(0, owner)
        val general = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")
        var gp = 0; var fp = 0; var stack = 1
        val arguments = linkedMapOf<String, String>()
        for (type in types) {
            val floating = type == "float" || type == "double"
            val location = when {
                floating && fp < 8 -> "xmm${fp++}"
                !floating && gp < general.size -> general[gp++]
                else -> "${if (type == "float") "dword" else "qword"} ptr [rsp + ${8 * stack++}]"
            }
            arguments[location] = type
        }
        val result = descriptor.substring(at + 1)
        return Signature(arguments, if (result == "V") "void" else ClassNameUtils.descriptorToType(result), shape.isStatic, checkedExceptions(owner, shape))
    }
    private fun checkedExceptions(owner: String, shape: PlatformMethodLines.Shape): Set<String> = try {
        val type = Class.forName(owner, false, null)
        val exceptions = if (shape.name == "<init>") type.declaredConstructors.singleOrNull {
            it.parameterTypes.joinToString("", "(", ")V") { p -> p.descriptorString() } == shape.descriptor
        }?.exceptionTypes else type.declaredMethods.singleOrNull {
            it.name == shape.name && it.parameterTypes.joinToString("", "(", ")") { p -> p.descriptorString() } + it.returnType.descriptorString() == shape.descriptor
        }?.exceptionTypes
        exceptions.orEmpty().filter { !RuntimeException::class.java.isAssignableFrom(it) && !Error::class.java.isAssignableFrom(it) }.map { it.name }.toSet()
    } catch (_: ReflectiveOperationException) { emptySet() } catch (_: LinkageError) { emptySet() }

}
