package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.ProgramAnalyzer
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer
import javax.lang.model.SourceVersion

/**
 * Recovers application fields which Graal kept only in the reachable-field
 * table. That table deliberately contains the declaring class and name, but
 * omits the descriptor and Java modifiers. A declaration is therefore emitted
 * only when independent layout and use evidence leaves one useful source shape.
 */
object NativeReachableFields {
    data class Field(val name: String, val type: String, val modifiers: Int)

    private data class MetadataLayout(val hubSlot: Long, val indexSlot: Long, val encoding: ByteArray)

    fun recover(
        binary: BinaryFile,
        results: List<ProgramAnalyzer.ClassResult>,
        hierarchy: Map<String, TypeHierarchyAnalyzer.TypeInfo>
    ): Map<String, List<Field>> {
        if (binary !is Amd64BinaryFile) return emptyMap()
        val sources = results.flatMap { result -> result.methods.mapNotNull { it.result?.javaCode } }
        val combined = sources.joinToString("\n")
        val literalStrings = Regex("""System\.out\.println\(\"((?:\\.|[^\"\\])*)\"\);""")
            .findAll(combined).map { it.groupValues[1] }.distinct().toList()
        if (literalStrings.size != 1 || !combined.contains(".getFields(") ||
            !combined.contains(".getDeclaredFields(")) return emptyMap()

        val applicationClasses = results.mapTo(linkedSetOf()) { it.className }
        val layout = metadataLayout(binary) ?: return emptyMap()
        val hubs = applicationHubs(binary, applicationClasses)
        if (hubs.isEmpty()) return emptyMap()
        val names = hubs.mapNotNull { (owner, hub) ->
            val metadata = binary.readHeapReference(hub, layout.hubSlot) ?: return@mapNotNull null
            if (binary.heapObjectClassName(metadata) != "com.oracle.svm.core.hub.DynamicHub\$ReflectionMetadata") {
                return@mapNotNull null
            }
            val index = binary.readHeapWord(metadata, layout.indexSlot)?.takeIf { it >= 0 } ?: return@mapNotNull null
            decodeReachableOnly(layout.encoding, index, binary)?.let { owner to it }
        }.toMap()
        if (names.isEmpty()) return emptyMap()

        val layoutSlot = instanceLayoutSlot(binary, hubs) ?: return emptyMap()
        val objectHub = findHub(binary, "java.lang.Object") ?: return emptyMap()
        val objectSize = binary.readHeapWord(objectHub, layoutSlot)?.takeIf { it == Constants.OBJECT_ALIGNMENT } ?: return emptyMap()

        return names.mapNotNull { (owner, fieldNames) ->
            if (fieldNames.size != 1) return@mapNotNull null
            val fieldName = fieldNames.single()
            if (!SourceVersion.isIdentifier(fieldName) || SourceVersion.isKeyword(fieldName)) return@mapNotNull null
            val descendants = hierarchy.values.filter { type ->
                type.className in applicationClasses && inherits(type.className, owner, hierarchy)
            }
            val observed = descendants.filter { observesRuntimeClass(combined, it.className) }
            if (observed.size != 1) return@mapNotNull null
            val childHub = hubs[observed.single().className] ?: return@mapNotNull null
            val childSize = binary.readHeapWord(childHub, layoutSlot) ?: return@mapNotNull null
            // One metadata field and one aligned subclass slot prove that the
            // otherwise eliminated value belongs to this inheritance chain.
            if (childSize != objectSize + Constants.OBJECT_ALIGNMENT) return@mapNotNull null
            owner to listOf(Field(fieldName, "String", java.lang.reflect.Modifier.PROTECTED))
        }.toMap()
    }

    /** getClass on an allocation can be folded into a proven image Class
     * literal. Both emitted forms must reach the existing metadata/layout
     * recovery; changing expression spelling must not drop reflected fields. */
    internal fun observesRuntimeClass(source: String, className: String): Boolean {
        val code = Regex("\"(?:\\\\.|[^\"\\\\])*\"|'(?:\\\\.|[^'\\\\])*'|//[^\\n]*|/\\*[\\s\\S]*?\\*/")
            .replace(source, " ")
        val simple = Regex.escape(className.substringAfterLast('.'))
        if (Regex("(?<![A-Za-z0-9_$])new\\s+$simple\\s*\\(").containsMatchIn(code)) return true
        val owner = Regex.escape(className)
        return Regex("(?<![A-Za-z0-9_$.])$owner\\s*\\.\\s*class\\s*\\.\\s*get(?:Declared)?Fields\\s*\\(\\s*\\)")
            .containsMatchIn(code)
    }

    private fun inherits(
        className: String,
        ancestor: String,
        hierarchy: Map<String, TypeHierarchyAnalyzer.TypeInfo>
    ): Boolean {
        val seen = hashSetOf<String>()
        var current = hierarchy[className]?.superClassName
        while (current != null && seen.add(current)) {
            if (current == ancestor) return true
            current = hierarchy[current]?.superClassName
        }
        return false
    }

    private fun applicationHubs(binary: BinaryFile, classes: Set<String>): Map<String, Long> {
        val found = linkedMapOf<String, Long>()
        for (offset in binary.getHeapBaseOffset() until binary.getHeapEndOffset() - 128 step Constants.OBJECT_ALIGNMENT.toLong()) {
            if (binary.heapObjectClassName(offset) != "java.lang.Class") continue
            val name = (binary.getInstanceFromHeap(offset)?.value as? ClassInstanceInfo)?.name ?: continue
            if (name in classes) found[name] = offset
        }
        return found
    }

    private fun findHub(binary: BinaryFile, wanted: String): Long? {
        for (offset in binary.getHeapBaseOffset() until binary.getHeapEndOffset() - 128 step Constants.OBJECT_ALIGNMENT.toLong()) {
            if (binary.heapObjectClassName(offset) != "java.lang.Class") continue
            val name = (binary.getInstanceFromHeap(offset)?.value as? ClassInstanceInfo)?.name ?: continue
            if (name == wanted) return offset
        }
        return null
    }

    /** Locate layoutEncoding by invariants shared by all supported images,
     * rather than by a version-specific DynamicHub field offset. */
    private fun instanceLayoutSlot(binary: BinaryFile, applicationHubs: Map<String, Long>): Long? {
        val objectHub = findHub(binary, "java.lang.Object") ?: return null
        val stringHub = findHub(binary, "java.lang.String") ?: return null
        return (4L..128L step 4).filter { slot ->
            val objectSize = binary.readHeapWord(objectHub, slot) ?: return@filter false
            val stringSize = binary.readHeapWord(stringHub, slot) ?: return@filter false
            objectSize == Constants.OBJECT_ALIGNMENT && stringSize > objectSize &&
                stringSize % Constants.OBJECT_ALIGNMENT == 0 && applicationHubs.values.all { hub ->
                    val value = binary.readHeapWord(hub, slot) ?: return@all false
                    value >= objectSize && value % Constants.OBJECT_ALIGNMENT == 0 && value <= 1 shl 20
                }
        }.singleOrNull()
    }

    private fun metadataLayout(binary: BinaryFile): MetadataLayout? {
        val fields = flow(binary, "java.lang.Class", "getDeclaredFields0") ?: return null
        val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
        val slots = fields.instructions.values.mapNotNull { instruction ->
            if (instruction.op != "mov") return@mapNotNull null
            val memory = instruction.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return@mapNotNull null
            if (memory.base != "r14" || memory.index == null || memory.scale != 8 || memory.bytes != 4) return@mapNotNull null
            val root = NativeFieldRead.scalar(fields, instruction.address, memory.index, owner) ?: return@mapNotNull null
            if (root.bytes == 4) root.offset to memory.offset else null
        }.distinct()

        val parser = flow(binary, "com.oracle.svm.core.reflect.target.ReflectionMetadataDecoderImpl", "parseFields")
            ?: return null
        val encodings = parser.instructions.values.mapNotNull { instruction ->
            if (instruction.op != "mov") return@mapNotNull null
            val memory = instruction.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return@mapNotNull null
            if (memory.base != "r14" || memory.index != null || memory.bytes != 4) return@mapNotNull null
            val raw = binary.readIntFromHeap(memory.offset).toLong() and 0xffffffffL
            val array = raw * Constants.OBJECT_ALIGNMENT
            if (binary.heapObjectClassName(array) != "[B") return@mapNotNull null
            val count = binary.readHeapWord(array, Constants.HEAP_PTR_LENGTH.toLong())
                ?.takeIf { it in 1..(64 * 1024 * 1024) } ?: return@mapNotNull null
            runCatching { binary.readHeapBytes(array + Constants.HEAP_PTR_LENGTH + Constants.ARRAY_LENGTH_LENGTH, count) }
                .getOrNull()
        }.distinctBy { it.contentHashCode() }
        if (encodings.size != 1) return null

        val viable = slots.filter { (hubSlot, indexSlot) ->
            var matched = false
            for (offset in binary.getHeapBaseOffset() until binary.getHeapEndOffset() - 128 step Constants.OBJECT_ALIGNMENT.toLong()) {
                if (binary.heapObjectClassName(offset) != "java.lang.Class") continue
                val metadata = binary.readHeapReference(offset, hubSlot) ?: continue
                if (binary.heapObjectClassName(metadata) != "com.oracle.svm.core.hub.DynamicHub\$ReflectionMetadata") continue
                val index = binary.readHeapWord(metadata, indexSlot) ?: continue
                if (index >= 0) matched = true
            }
            matched
        }
        val (hubSlot, indexSlot) = viable.singleOrNull() ?: return null
        return MetadataLayout(hubSlot, indexSlot, encodings.single())
    }

    private fun flow(binary: BinaryFile, owner: String, name: String): NativeValueFlow? {
        val methods = binary.svmMapping().getMappedMethods().values.filter { it.className == owner && it.methodName == name }
        return methods.map { method ->
            val native = NativeStaticInitialization.graph(binary, method.address) ?: return null
            NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
                exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
                preservedCalls = native.preservedCalls) ?: return null
        }.distinct().singleOrNull()
    }

    /** GraalVM 21 reachable fields have exactly flags + member-name index.
     * Reject complete, hiding, heap and negative-query records instead of
     * attempting to reinterpret a different metadata version. */
    private fun decodeReachableOnly(bytes: ByteArray, start: Int, binary: BinaryFile): List<String>? {
        if (start !in bytes.indices) return null
        var position = start
        fun unsigned(): Long? {
            var sum = 0L
            var shift = 0
            repeat(11) {
                if (position !in bytes.indices) return null
                val value = bytes[position++].toInt() and 0xff
                sum += value.toLong() shl shift
                if (value < 192) return sum
                shift += 6
            }
            return null
        }
        fun signed(): Int? {
            val value = unsigned() ?: return null
            return ((value ushr 1) xor -(value and 1)).toInt()
        }
        val count = unsigned()?.toInt()?.takeIf { it in 1..256 } ?: return null
        val memberNames = binary.svmMapping().getFields()?.memberNames ?: return null
        return (0 until count).map {
            val flags = unsigned()?.toInt() ?: return null
            if (flags != 0) return null
            val index = signed()?.takeIf { it in memberNames.indices } ?: return null
            memberNames[index].takeIf { it.isNotBlank() } ?: return null
        }
    }
}
