package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.ir1.analysis.*
import java.nio.file.Files
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import java.nio.file.StandardOpenOption.CREATE_NEW

/** Graal image-heap resource storage, independent of business class selection.
 * ABI names select runtime readers, never application resources. Field locations
 * come from those readers and are checked against the actual typed heap objects.
 * Unsupported records remain visible in the manifest, not empty resource files. */
internal class ImageResources(private val binary: BinaryFile) {
    data class Record(val key: Long, val module: Long?, val name: String, val kind: String,
                      val fromJar: Boolean?, val data: List<ByteArray>)
    data class Result(val table: Long, val records: List<Record>)
    private val hubs = Hubs.of(binary)
    private val mapping = binary.svmMapping()
    private val abi = TargetAbi.of(binary)
    private val graphs = hashMapOf<String, NativeValueFlow?>()
    private fun graph(name: String): NativeValueFlow? = graphs.getOrPut(name) { graph0(name) }
    private fun graph0(name: String): NativeValueFlow? {
        val method = mapping.getMappedMethods().values.singleOrNull { it.qualifiedName == name } ?: return null
        val graph = NativeStaticInitialization.graph(binary, method.address) ?: return null
        return NativeValueFlow.create(graph.instructions.values.toList(), true, graph.exceptionTargets,
            graph.terminatingCalls, graph.preservedCalls, abi = TargetAbi.of(binary))
    }
    private fun bounded(type: String, offset: Long, bytes: Int) =
        hubs.fixedFieldsSize(type)?.let { offset >= 4 && offset + bytes <= it } == true

    /** Reads rooted in the ABI receiver, including full-width stack spills. */
    private fun fields(name: String, bytes: Int): Set<Long> {
        val flow = graph(name) ?: return emptySet()
        val abi = flow.abi
        return flow.instructions.values.mapNotNull { i ->
            val isLoad = if (i.arm64) i.op in setOf("ldr", "ldrb", "ldrh", "ldur", "ldurb", "ldurh", "ldrsb", "ldrsh", "ldrsw")
                         else i.op in setOf("mov", "movzx")
            if (!isLoad) return@mapNotNull null
            val m = if (i.arm64) NativeValueFlow.arm64Memory(i, i.args.last()) else NativeValueFlow.memory(i.args.last())
            if (m == null || m.index != null || m.bytes != bytes || NativeScalarEntry.register(flow, i.address, m.base, 8) != abi.javaIntParams[0]) return@mapNotNull null
            m.offset.takeIf { bounded(name.substringBeforeLast('.'), it, bytes) }
        }.toSet()
    }
    private fun getter(name: String, bytes: Int): Long? {
        val flow = graph(name) ?: return null
        val abi = flow.abi
        // A contiguous fallthrough getter with one receiver read, no calls and
        // no other write to its result. Byte booleans use movzx, not mov.
        val candidates = fields(name, bytes)
        val offset = candidates.singleOrNull() ?: return null
        var at = flow.instructions.keys.minOrNull() ?: return null
        var result = false
        repeat(128) {
            val i = flow.instructions[at] ?: return null
            if (i.op == "ret") return offset.takeIf { result }
            if (NativeValueFlow.isCall(i) || NativeValueFlow.isUnconditionalJump(i) || i.op in setOf("ud2", "int3", "brk", "udf")) return null
            if (abi.intReturnReg in (i.writeEffects?.writes ?: return null)) {
                val m = i.args.lastOrNull()?.let { if (i.arm64) NativeValueFlow.arm64Memory(i, it) else NativeValueFlow.memory(it) }
                result = if (i.arm64) {
                    when {
                        i.op in setOf("ldr", "ldrb", "ldrh", "ldur", "ldurb", "ldurh") &&
                            m?.base == abi.javaIntParams[0] && m.index == null && m.offset == offset && m.bytes == bytes -> true
                        i.op == "add" && result && bytes == 4 && i.args.size >= 3 &&
                            i.args[1] == abi.heapBaseReg && i.args[2] == abi.intReturnReg &&
                            i.args.getOrNull(3)?.trim() == "lsl #3" -> true
                        else -> false
                    }
                } else {
                    when {
                        i.op in setOf("mov", "movzx") && m?.base == abi.intArgReg(0) && m.index == null && m.offset == offset && m.bytes == bytes -> true
                        i.op == "lea" && result && bytes == 4 && m?.base == "r14" && m.index == "rax" && m.scale == 8 && m.offset == 0L -> true
                        else -> false
                    }
                }
            }
            at += i.size
        }
        return null
    }
    private fun root(): Long? {
        val flow = graph("$RESOURCES.get") ?: graph("$RESOURCES.getAtRuntime") ?: graph("$RESOURCES.getEntry")
        if (flow != null) {
            val abi = flow.abi
            val scalar = NativeScalarFlow(flow)
            val fromCode = flow.instructions.values.filter { i -> NativeValueFlow.isCall(i) && NativeValueFlow.callTarget(i)
                ?.let { mapping.getMethodInfo(it)?.qualifiedName } == "$MAP.get" }.mapNotNull { call ->
                val definition = scalar.wordDefinitions(call.address, abi.javaIntParams[0])?.singleOrNull() ?: return@mapNotNull null
                val i = flow.instructions[definition.address] ?: return@mapNotNull null
                val m = if (i.arm64) NativeValueFlow.arm64Memory(i, i.args.last()) else NativeValueFlow.memory(i.args.last())
                if (m == null || m.base != abi.heapBaseReg || m.index != null) return@mapNotNull null
                val objectOffset = when {
                    i.op == "lea" -> m.offset
                    (if (i.arm64) i.op in setOf("ldr", "ldur") else i.op == "mov") && m.bytes == 4 -> binary.readHeapReference(m.offset, 0)
                    else -> null
                }
                objectOffset?.takeIf { binary.heapObjectClassName(it) == MAP }
            }.distinct().singleOrNull()
            if (fromCode != null) return fromCode
        }
        // GraalVM 25+: Resources is a MultiLayeredImageSingleton whose `resources` field
        // is an EconomicMapImpl holding ModuleInstanceResourceKey/Pair keys.
        return rootFromHeapSingleton()
    }

    private fun rootFromHeapSingleton(): Long? {
        val resHub = hubs.hub(RESOURCES) ?: return null
        val resSize = hubs.fixedFieldsSize(RESOURCES)?.takeIf { it in 8..256 } ?: return null
        val heapBase = binary.getHeapBaseOffset()
        val heapEnd = binary.getHeapEndOffset()
        val chunk = 1 shl 20
        val resInstances = ArrayList<Long>()
        var at = heapBase
        while (at < heapEnd) {
            val len = minOf(chunk.toLong(), heapEnd - at).toInt() and 7.inv()
            if (len <= 0) break
            val data = try { binary.readHeapBytes(at, len) } catch (_: Throwable) { break }
            var i = 0
            while (i + 4 <= len) {
                val v = (data[i].toLong() and 0xff) or ((data[i + 1].toLong() and 0xff) shl 8) or
                    ((data[i + 2].toLong() and 0xff) shl 16) or ((data[i + 3].toLong() and 0xff) shl 24)
                if ((((v and 0xffffffffL) ushr 5) shl 3) == resHub.offset) {
                    resInstances.add(at + i)
                }
                i += 8
            }
            at += len
        }
        val resObj = resInstances.singleOrNull() ?: return null
        val mapCandidates = (4L..resSize.toLong() - 4 step 4).mapNotNull { off ->
            val ref = binary.readHeapReference(resObj, off) ?: return@mapNotNull null
            if (binary.heapObjectClassName(ref) != MAP) return@mapNotNull null
            val entries = mapEntriesArray(ref) ?: return@mapNotNull null
            val cnt = array(entries, OBJECT_ARRAY)?.takeIf { it >= 2 && it % 2 == 0 } ?: return@mapNotNull null
            val hasResourceKey = (0 until minOf(cnt, 32) step 2).any { idx ->
                val k = binary.readHeapReference(entries, 8 + idx * 4L) ?: return@any false
                binary.heapObjectClassName(k) in setOf(PAIR, MODULE_KEY, MODULE_NAME_KEY)
            }
            ref.takeIf { hasResourceKey }
        }.distinct()
        return mapCandidates.singleOrNull()
    }

    private fun mapEntriesArray(table: Long): Long? {
        val fromGet = typedField(table, fields("$MAP.get", 4), OBJECT_ARRAY)
        if (fromGet != null) return fromGet
        val size = hubs.fixedFieldsSize(MAP)?.takeIf { it in 8..128 } ?: return null
        return (4L..size.toLong() - 4 step 4).mapNotNull { off ->
            binary.readHeapReference(table, off)?.takeIf { binary.heapObjectClassName(it) == OBJECT_ARRAY }
        }.singleOrNull()
    }

    private fun array(objectOffset: Long, type: String): Int? {
        if (binary.heapObjectClassName(objectOffset) != type) return null
        val elemSize = if (type == "[B") 1L else 4L
        return binary.readHeapWord(objectOffset, 4)?.takeIf { len ->
            len >= 0 && objectOffset + 8L + len.toLong() * elemSize <= binary.getHeapEndOffset()
        }
    }
    private fun typedField(objectOffset: Long, offsets: Set<Long>, type: String): Long? = offsets.mapNotNull { offset ->
        binary.readHeapReference(objectOffset, offset)?.takeIf { binary.heapObjectClassName(it) == type }
    }.singleOrNull()
    private fun string(objectOffset: Long): String? =
        (binary.getInstanceFromHeap(objectOffset)?.value as? StringInstanceInfo)?.value

    fun read(): Result? {
        val table = root() ?: return null
        val entries = mapEntriesArray(table) ?: return null
        val count = array(entries, OBJECT_ARRAY)?.takeIf { it % 2 == 0 } ?: return null
        val pairFieldsByType = HashMap<String, Pair<Long, Long?>>()
        fun keyFieldsFor(keyType: String): Pair<Long, Long?>? = pairFieldsByType.getOrPut(keyType) {
            val fromEq = fields("$keyType.equals", 4)
            val sz = hubs.fixedFieldsSize(keyType)?.takeIf { it in 12..64 } ?: return null
            val candidateSlots = if (fromEq.size == 2) fromEq.sorted() else (4L..sz.toLong() - 4 step 4).toList()
            val sampleKeys = (0 until count step 2).mapNotNull { idx ->
                binary.readHeapReference(entries, 8 + idx * 4L)?.takeIf { binary.heapObjectClassName(it) == keyType }
            }
            if (sampleKeys.isEmpty()) return null
            val alwaysStringSlots = candidateSlots.filter { off ->
                sampleKeys.all { k ->
                    val r = binary.readHeapReference(k, off) ?: return@all false
                    binary.heapObjectClassName(r) == "java.lang.String"
                }
            }
            val nameOff = alwaysStringSlots.singleOrNull() ?: return null
            val otherSlots = candidateSlots.filter { it != nameOff }
            val moduleCandidates = otherSlots.filter { off ->
                var hasNonNull = false
                for (k in sampleKeys) {
                    val w = binary.readHeapWord(k, off) ?: return@filter false
                    if (w == 0) continue
                    val r = binary.readHeapReference(k, off) ?: return@filter false
                    if (binary.heapObjectClassName(r) !in setOf("java.lang.Module", "java.lang.String")) return@filter false
                    hasNonNull = true
                }
                hasNonNull
            }
            val moduleOff = when (moduleCandidates.size) {
                1 -> moduleCandidates.single()
                0 -> {
                    // All sampled keys are in the unnamed module (every non-name slot is 0).
                    if (otherSlots.all { off -> sampleKeys.all { k -> binary.readHeapWord(k, off) == 0 } }) null
                    else return null
                }
                else -> return null
            }
            // Any remaining slots beyond (nameOff, moduleOff) must be zero padding across all keys.
            val paddingSlots = otherSlots.filter { it != moduleOff }
            if (paddingSlots.any { off -> sampleKeys.any { k -> binary.readHeapWord(k, off) != 0 } }) return null
            nameOff to moduleOff
        }
        val entrySize = hubs.fixedFieldsSize(ENTRY)?.takeIf { it in 12..64 }
        val dataField = getter("$ENTRY.getData", 4) ?: entrySize?.let { sz ->
            // On GraalVM 25 ResourceStorageEntry.getData may be inlined; locate the single List reference slot.
            (4L..sz.toLong() - 4 step 4).singleOrNull { off ->
                (0 until minOf(count, 64) step 2).any { idx ->
                    val rawVal = unwrapEntryValue(binary.readHeapReference(entries, 12 + idx * 4L))
                    if (rawVal == null || binary.heapObjectClassName(rawVal) != ENTRY) return@any false
                    val listRef = binary.readHeapReference(rawVal, off) ?: return@any false
                    binary.heapObjectClassName(listRef) in setOf(LIST, IMMUTABLE_LIST12, IMMUTABLE_LISTN)
                }
            }
        } ?: return null
        val list12ElementSlots: List<Long>? by lazy {
            val fromGet = fields("$IMMUTABLE_LIST12.get", 4)
            if (fromGet.size == 2) return@lazy fromGet.sorted()
            val sz = hubs.fixedFieldsSize(IMMUTABLE_LIST12)?.takeIf { it in 12..32 } ?: return@lazy null
            val sampleLists = (0 until count step 2).mapNotNull { idx ->
                val rawVal = unwrapEntryValue(binary.readHeapReference(entries, 12 + idx * 4L)) ?: return@mapNotNull null
                if (binary.heapObjectClassName(rawVal) != ENTRY) return@mapNotNull null
                binary.readHeapReference(rawVal, dataField)?.takeIf { binary.heapObjectClassName(it) == IMMUTABLE_LIST12 }
            }
            if (sampleLists.isEmpty()) return@lazy null
            val valid = (4L..sz.toLong() - 4 step 4).filter { off ->
                sampleLists.all { l ->
                    val w = binary.readHeapWord(l, off) ?: return@all false
                    if (w == 0) return@all true
                    val elem = binary.readHeapReference(l, off) ?: return@all false
                    binary.heapObjectClassName(elem) in setOf("[B", "java.lang.Object")
                } && sampleLists.any { l ->
                    val elem = binary.readHeapReference(l, off) ?: return@any false
                    binary.heapObjectClassName(elem) in setOf("[B", "java.lang.Object")
                }
            }
            valid.takeIf { it.size == 2 }
        }
        val directoryField = getter("$ENTRY.isDirectory", 1)
        val jarField = getter("$ENTRY.isFromJar", 1)
        val sizeField = getter("$LIST.size", 4)
        val listFields = fields("$LIST.get", 4)
        val records = arrayListOf<Record>()
        val keys = hashSetOf<Pair<Long?, String>>()
        for (i in 0 until count step 2) {
            val key = binary.readHeapReference(entries, 8 + i * 4L) ?: continue // deleted/unused map slot
            val keyType = binary.heapObjectClassName(key) ?: return null
            if (keyType !in setOf(PAIR, MODULE_KEY, MODULE_NAME_KEY)) return null
            val (nameOff, moduleOff) = keyFieldsFor(keyType) ?: return null
            val nameRef = binary.readHeapReference(key, nameOff)?.takeIf {
                binary.heapObjectClassName(it) == "java.lang.String"
            } ?: return null
            val name = string(nameRef) ?: return null
            val module = moduleOff?.let { binary.readHeapReference(key, it) }
            if (module != null && binary.heapObjectClassName(module) !in setOf("java.lang.Module", "java.lang.String")) return null
            if (!keys.add(module to name)) return null
            val value = unwrapEntryValue(binary.readHeapReference(entries, 12 + i * 4L)) ?: return null
            when (binary.heapObjectClassName(value)) {
                BASE -> records.add(Record(key, module, name, "negative-or-missing-metadata", null, emptyList()))
                EXCEPTION -> records.add(Record(key, module, name, "resource-exception", null, emptyList()))
                ENTRY -> {
                    val list = binary.readHeapReference(value, dataField) ?: return null
                    val data = readByteArrayList(list, sizeField, listFields, list12ElementSlots) ?: return null
                    val directory = if (directoryField != null) {
                        binary.readHeapBytes(value + directoryField, 1).single().toInt().also { if (it !in 0..1) return null } == 1
                    } else {
                        // When isDirectory/isFromJar getters are inlined out of the binary, check
                        // empty-name/slash-terminated directory markers conservatively.
                        name.isEmpty() || name.endsWith("/")
                    }
                    val fromJar = if (jarField != null) {
                        binary.readHeapBytes(value + jarField, 1).single().toInt().also { if (it !in 0..1) return null } == 1
                    } else null
                    records.add(Record(key, module, name, if (directory) "directory" else "file", fromJar, data))
                }
                else -> return null
            }
        }
        return Result(table, records)
    }

    private val collisionOffsets: Set<Long> by lazy {
        val getFlow = graph("$MAP.get")
        val abi = getFlow?.abi ?: TargetAbi.of(binary)
        val fromGet = getFlow?.instructions?.values?.mapNotNull { ins ->
            val isLoad = if (ins.arm64) ins.op in setOf("ldr", "ldur") else ins.op == "mov"
            if (!isLoad) return@mapNotNull null
            val m = if (ins.arm64) NativeValueFlow.arm64Memory(ins, ins.args.last()) else NativeValueFlow.memory(ins.args.last())
            if (m == null) return@mapNotNull null
            m.offset.takeIf { m.bytes == 4 && m.base == abi.heapBaseReg && m.index != null && m.scale == 8 && bounded("$MAP\$CollisionLink", it, 4) }
        }?.toSet().orEmpty()
        if (fromGet.isNotEmpty()) fromGet
        else hubs.fixedFieldsSize("$MAP\$CollisionLink")?.takeIf { it in 8..64 }?.let { sz -> (4L..sz.toLong() - 4 step 4).toSet() }.orEmpty()
    }

    private fun unwrapEntryValue(raw: Long?): Long? {
        var value = raw ?: return null
        if (binary.heapObjectClassName(value) == "$MAP\$CollisionLink") {
            value = collisionOffsets.mapNotNull { binary.readHeapReference(value, it) }.filter {
                binary.heapObjectClassName(it) in setOf(ENTRY, BASE, EXCEPTION, CONDITIONAL_VALUE)
            }.singleOrNull() ?: return null
        }
        if (binary.heapObjectClassName(value) == CONDITIONAL_VALUE) {
            val crvSize = hubs.fixedFieldsSize(CONDITIONAL_VALUE)?.takeIf { it in 8..64 } ?: return null
            value = (4L..crvSize.toLong() - 4 step 4).mapNotNull { binary.readHeapReference(value, it) }.filter {
                binary.heapObjectClassName(it) in setOf(ENTRY, BASE, EXCEPTION)
            }.singleOrNull() ?: return null
        }
        return value
    }

    private fun readByteArrayList(list: Long, arrayListSizeField: Long?, arrayListFields: Set<Long>, list12ElementSlots: List<Long>?): List<ByteArray>? {
        return when (binary.heapObjectClassName(list)) {
            LIST -> {
                val sf = arrayListSizeField ?: return null
                val size = binary.readHeapWord(list, sf)?.takeIf { it in 0..1_000_000 } ?: return null
                val values = typedField(list, arrayListFields, OBJECT_ARRAY) ?: return null
                if (size > (array(values, OBJECT_ARRAY) ?: return null)) return null
                (0 until size).map { n ->
                    val bytes = binary.readHeapReference(values, 8 + n * 4L) ?: return null
                    val length = array(bytes, "[B") ?: return null
                    binary.readHeapBytes(bytes + 8, length)
                }
            }
            IMMUTABLE_LIST12 -> {
                val slots = list12ElementSlots ?: return null
                val out = ArrayList<ByteArray>(2)
                for (off in slots) {
                    val elem = binary.readHeapReference(list, off) ?: continue
                    when (binary.heapObjectClassName(elem)) {
                        "[B" -> {
                            val length = array(elem, "[B") ?: return null
                            out.add(binary.readHeapBytes(elem + 8, length))
                        }
                        // ImmutableCollections.EMPTY sentinel (`new Object()`) for single-element List12
                        "java.lang.Object" -> {}
                        else -> return null
                    }
                }
                out
            }
            IMMUTABLE_LISTN -> {
                val sz = hubs.fixedFieldsSize(IMMUTABLE_LISTN)?.takeIf { it in 8..32 } ?: return null
                val values = (4L..sz.toLong() - 4 step 4).mapNotNull { off ->
                    binary.readHeapReference(list, off)?.takeIf { binary.heapObjectClassName(it) == OBJECT_ARRAY }
                }.singleOrNull() ?: return null
                val size = array(values, OBJECT_ARRAY) ?: return null
                (0 until size).map { n ->
                    val bytes = binary.readHeapReference(values, 8 + n * 4L) ?: return null
                    val length = array(bytes, "[B") ?: return null
                    binary.readHeapBytes(bytes + 8, length)
                }
            }
            else -> null
        }
    }

    companion object {
        private const val RESOURCES = "com.oracle.svm.core.jdk.Resources"
        private const val MAP = "org.graalvm.collections.EconomicMapImpl"
        private const val PAIR = "org.graalvm.collections.Pair"
        private const val MODULE_KEY = "com.oracle.svm.core.jdk.Resources\$ModuleInstanceResourceKey"
        private const val MODULE_NAME_KEY = "com.oracle.svm.core.jdk.Resources\$ModuleNameResourceKey"
        private const val CONDITIONAL_VALUE = "com.oracle.svm.core.configure.ConditionalRuntimeValue"
        private const val ENTRY = "com.oracle.svm.core.jdk.resources.ResourceStorageEntry"
        private const val BASE = "com.oracle.svm.core.jdk.resources.ResourceStorageEntryBase"
        private const val EXCEPTION = "com.oracle.svm.core.jdk.resources.ResourceExceptionEntry"
        private const val LIST = "java.util.ArrayList"
        private const val IMMUTABLE_LIST12 = "java.util.ImmutableCollections\$List12"
        private const val IMMUTABLE_LISTN = "java.util.ImmutableCollections\$ListN"
        private const val OBJECT_ARRAY = "[Ljava.lang.Object;"

        fun safeName(name: String): Boolean = name.isNotEmpty() && '\\' !in name && ':' !in name &&
            name.none { it.code < 32 || it.code == 127 } && name.split('/').all { it.isNotEmpty() && it != "." && it != ".." }

        /** Creates new files only and refuses symlink traversal, including in a
         * previously existing output tree. Namespace/provider order is retained. */
        fun write(result: Result, root: Path): Int {
            val isMac = System.getProperty("os.name").orEmpty().lowercase().contains("mac")
            fun isMacOsSystemLink(path: Path): Boolean =
                isMac && path.parent == path.root && Files.isSymbolicLink(path) &&
                    runCatching { path.toRealPath() == Path.of("/private").resolve(path.fileName) }.getOrDefault(false)
            fun directory(path: Path) {
                // Validate ancestors before creating anything below them.
                path.parent?.let { directory(it) }
                if (isMacOsSystemLink(path)) return
                if (!Files.exists(path, NOFOLLOW_LINKS)) Files.createDirectory(path)
                require(Files.isDirectory(path, NOFOLLOW_LINKS)) { "Not a real directory: $path" }
            }
            directory(root.toAbsolutePath())
            var count = 0
            val names = result.records.filter { it.kind == "file" && safeName(it.name) }
                .groupBy { it.module }.mapValues { (_, records) -> records.map { it.name }.toSet() }
            fun classpathSafe(record: Record): Boolean {
                if (!safeName(record.name)) return false
                val peers = names[record.module].orEmpty()
                return peers.none { it != record.name && (it.startsWith(record.name + "/") || record.name.startsWith(it + "/")) }
            }
            val rows = result.records.mapIndexed { recordIndex, record ->
                val files = record.data.mapIndexed { provider, bytes ->
                    val relative = if (record.kind == "file" && classpathSafe(record)) {
                        val namespace = record.module?.let { "modules/$it" } ?: "unnamed"
                        "$namespace/$provider/${record.name}"
                    } else "stored-data/$recordIndex/$provider.bin"
                    val target = root.resolve(relative)
                    directory(target.toAbsolutePath().parent)
                    Files.write(target, bytes, CREATE_NEW)
                    count++
                    mapOf("provider" to provider, "path" to relative, "bytes" to bytes.size,
                        "sha256" to java.security.MessageDigest.getInstance("SHA-256").digest(bytes).joinToString("") { "%02x".format(it) })
                }
                mapOf("key" to record.key, "moduleObject" to record.module, "name" to record.name,
                    "kind" to record.kind, "fromJar" to record.fromJar, "classpathSafe" to classpathSafe(record), "data" to files)
            }
            val manifest = mapOf("table" to result.table, "records" to rows,
                "scope" to "Graal heap resource bytes; named modules retain binary identity; no automatic classpath merge or exception reconstruction")
            Files.writeString(root.resolve("manifest.json"), io.vlinx.configutils.JSONUtils.toJson(manifest), CREATE_NEW)
            return count
        }
    }
}
