package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Reflection objects are build-time constants, but their layout is not an
 * API. Read it through the binary's own mapped getters. */
internal class NativeReflectiveMember(private val binary: BinaryFile) {
    data class Member(val kind: String, val owner: String, val name: String?, val parameters: List<String>) {
        fun expression(): String {
            fun quoted(s: String) = "\"" + io.vlinx.image.analyzer.util.StringUtils.unEscapeString(s) + "\""
            fun type(s: String): String = when (s) {
                "boolean", "byte", "short", "char", "int", "long", "float", "double", "void" -> "$s.class"
                else -> "Class.forName(${quoted(s)})"
            }
            val args = parameters.map(::type)
            return "Class.forName(${quoted(owner)})." + when (kind) {
                "java.lang.reflect.Constructor" -> "getDeclaredConstructor(${args.joinToString(", ")})"
                "java.lang.reflect.Method" -> "getDeclaredMethod(${(listOf(quoted(name!!)) + args).joinToString(", ")})"
                else -> "getDeclaredField(${quoted(name!!)})"
            }
        }
    }
    private val layouts = HashMap<Pair<String, String>, NativeFieldRead.Read?>()
    data class Field(val owner: String, val name: String, val type: String, val modifiers: Int, val offset: Int)

    fun modifiers(offset: Long): Int? {
        val owner = binary.heapObjectClassName(offset) ?: return null
        val layout = layouts.getOrPut(owner to "getModifiers") {
            NativeHeapGetter.field(binary, owner, "getModifiers", false)
        }?.takeIf { it.bytes == 4 } ?: return null
        return binary.readHeapWord(offset, layout.offset)
    }

    private val fieldTypeLayout: NativeFieldRead.Read? by lazy {
        val declaring = NativeHeapGetter.field(binary, "java.lang.reflect.Field", "getDeclaringClass", true)
        val method = binary.svmMapping().getMappedMethods().values.singleOrNull {
            it.qualifiedName == "java.lang.reflect.Field.toString"
        }
        val flow = method?.let { entryFlow(it.address) }
        if (declaring == null || flow == null) null else {
            val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
            // Field.toString renders its declaring class and its field type.
            // Exclude the independently proved declaring-class getter.
            val reads = flow.instructions.values.filter { it.op == "call" && NativeValueFlow.number(it.args.first())
                ?.let { target -> binary.svmMapping().getMethodName(target)?.substringBefore('(') } == "java.lang.Class.getTypeName" }
                .map { NativeFieldRead.reference(flow, it.address, "rdi", owner) ?: return@lazy null }
            if (declaring !in reads) null else reads.filter { it != declaring }.distinct().singleOrNull()
        }
    }

    private fun entryFlow(address: Long): NativeValueFlow? {
        val native = NativeStaticInitialization.graph(binary, address) ?: return null
        return NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
            exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
            preservedCalls = native.preservedCalls)
    }

    private val fieldOffsetLayout: NativeRootedFieldRead.Read? by lazy {
        val method = binary.svmMapping().getMappedMethods().values.singleOrNull {
            it.qualifiedName == "com.oracle.svm.core.reflect.target.UnsafeUtil.getFieldOffset"
        }
        method?.let { entryFlow(it.address) }?.let { flow ->
            val ret = flow.instructions.values.singleOrNull { it.op == "ret" } ?: return@let null
            val returning = hashSetOf<Long>()
            val todo = ArrayDeque<Long>(); todo.add(ret.address)
            while (todo.isNotEmpty()) {
                val at = todo.removeLast()
                if (returning.add(at)) todo.addAll(flow.predecessors[at].orEmpty())
            }
            // Error construction may call arbitrary code, but cannot reach a
            // returned offset. Successful paths must leave the Field untouched.
            if (returning.any { at ->
                val i = flow.instructions.getValue(at)
                val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
                i.op == "call" || memory != null && i.op !in setOf("cmp", "test", "nop", "lea") &&
                    memory.base !in setOf("rsp", "rbp", "r15")
            }) return@let null
            NativeRootedFieldRead.scalar(flow, ret.address, "rax", NativeValueFlow.Pointer(
                setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS))
        }
    }

    fun field(offset: Long): Field? {
        val member = read(offset)?.takeIf { it.kind == "java.lang.reflect.Field" } ?: return null
        val typeSlot = fieldTypeLayout?.takeIf { it.bytes == Constants.HEAP_PTR_LENGTH } ?: return null
        val typeObject = binary.readHeapReference(offset, typeSlot.offset) ?: return null
        val type = (binary.getInstanceFromHeap(typeObject)?.value as? ClassInstanceInfo)?.name ?: return null
        val slot = fieldOffsetLayout ?: return null
        val root = binary.readHeapReference(offset, slot.rootOffset) ?: offset
        if (binary.heapObjectClassName(root) != member.kind || read(root) != member) return null
        val fieldOffset = binary.readHeapWord(root, slot.offset)?.takeIf { it > 0 } ?: return null
        val modifiers = modifiers(offset)?.takeIf { it and 0xffff.inv() == 0 } ?: return null
        if (modifiers(root) != modifiers || binary.readHeapReference(root, typeSlot.offset) != typeObject) return null
        return Field(member.owner, member.name ?: return null, type, modifiers, fieldOffset)
    }
    private val copiedFields by lazy {
        binary.svmMapping().getMappedMethods().values.filter { it.className == "java.lang.reflect.Method" && it.methodName == "copy" }
            .flatMap { method ->
                val graph = NativeStaticInitialization.graph(binary, method.address) ?: return@flatMap emptyList()
                val flow = NativeValueFlow.create(graph.instructions.values.toList(), entryArguments = true,
                    exceptionTargets = graph.exceptionTargets, terminatingCalls = graph.terminatingCalls,
                    preservedCalls = graph.preservedCalls) ?: return@flatMap emptyList()
                val receiver = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
                flow.instructions.values.mapNotNull { i ->
                    if (i.op != "mov" || NativeScalarEntry.width(i.args.first()) != 4) return@mapNotNull null
                    val memory = NativeValueFlow.memory(i.args.last()) ?: return@mapNotNull null
                    if (memory.index == null && memory.bytes == 4 && memory.offset >= 0 &&
                        flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base)) == receiver) memory.offset else null
                }
            }.toSet()
    }
    fun methodAccessor(offset: Long): Long? {
        if (binary.heapObjectClassName(offset) != "java.lang.reflect.Method") return null
        return copiedFields.mapNotNull { field -> binary.readHeapReference(offset, field)?.takeIf {
            binary.heapObjectClassName(it) == "com.oracle.svm.core.reflect.SubstrateMethodAccessor"
        } }.distinct().singleOrNull()
    }
    private fun reference(objectOffset: Long, owner: String, getter: String, array: Boolean = false): Long? {
        val field = layouts.getOrPut(owner to getter) { NativeHeapGetter.field(binary, owner, getter, true, array) } ?: return null
        if (field.bytes != Constants.HEAP_PTR_LENGTH) return null
        val bits = binary.readHeapWord(objectOffset, field.offset)?.toLong()?.and(0xffffffffL) ?: return null
        return (bits * Constants.OBJECT_ALIGNMENT).takeIf { it > 0 }
    }
    fun declaringClass(offset: Long): Long? {
        val kind = binary.heapObjectClassName(offset) ?: return null
        return reference(offset, kind, "getDeclaringClass")
    }
    fun read(offset: Long): Member? {
        val kind = binary.heapObjectClassName(offset) ?: return null
        if (kind !in setOf("java.lang.reflect.Constructor", "java.lang.reflect.Method", "java.lang.reflect.Field")) return null
        val declaring = reference(offset, kind, "getDeclaringClass") ?: return null
        val owner = (binary.getInstanceFromHeap(declaring)?.value as? ClassInstanceInfo)?.name ?: return null
        val name = if (kind == "java.lang.reflect.Constructor") null else {
            val text = reference(offset, kind, "getName") ?: return null
            (binary.getInstanceFromHeap(text)?.value as? StringInstanceInfo)?.value ?: return null
        }
        val parameters = if (kind == "java.lang.reflect.Field") emptyList() else {
            val array = reference(offset, kind, "getParameterTypes", true) ?: return null
            if (binary.heapObjectClassName(array) != "[Ljava.lang.Class;") return null
            val count = binary.readHeapWord(array, Constants.HEAP_PTR_LENGTH.toLong()) ?: return null
            if (count !in 0..255) return null
            (0 until count).map { index ->
                val position = array + Constants.HEAP_PTR_LENGTH + Constants.ARRAY_LENGTH_LENGTH + index.toLong() * Constants.HEAP_PTR_LENGTH
                val element = binary.findArrayElementAt(position) ?: return null
                if (element.instance.offset != array || element.length != count) return null
                val encoded = binary.readArrayElement(element, index.toLong()) ?: return null
                (binary.getInstanceFromHeap(encoded * Constants.OBJECT_ALIGNMENT)?.value as? ClassInstanceInfo)?.name ?: return null
            }
        }
        return Member(kind, owner, name, parameters)
    }
}
