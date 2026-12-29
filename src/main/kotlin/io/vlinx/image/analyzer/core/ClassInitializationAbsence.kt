package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import java.nio.ByteBuffer
import java.nio.ByteOrder

/** Absence of <clinit> is different from already being initialized in the image.
 * Only the shared NO_INITIALIZER_INFO record, including all ancestors, permits
 * introducing a static bridge without an earlier initialization witness. */
internal class ClassInitializationAbsence private constructor(private val binary: BinaryFile) {
    private val hubs = Hubs.of(binary)
    private val absent by lazy { discover().orEmpty() }
    private val closures = hashMapOf<String, Set<String>?>()
    private val required = linkedSetOf<String>()

    private fun unchangedGeneratedInitialization(owner: String): Boolean {
        if (!hubs.isUser(owner)) return true
        val mapping = binary.svmMapping()
        val main = StaticFields.mainOwner(binary) ?: return false
        if (owner == main || Enums.of(binary).info(owner) != null ||
            ProgramFacts.of(binary).singletonOffsets(owner).isNotEmpty() ||
            StaticFields.declarations[owner].orEmpty().isNotEmpty() ||
            ClassInitialization.of(binary).required(owner)) return false
        return mapping.methodsOf(owner, "<clinit>").isEmpty()
    }

    fun requireAbsent(owner: String): Boolean {
        val closure = closures.getOrPut(owner) {
            ClassInitializerStates.closure(owner, { name -> hubs.hub(name)?.let {
                ClassInitializerStates.Parents(it.superName, it.interfaces)
            } }, absent::contains)
        } ?: return false
        if (!closure.all(::unchangedGeneratedInitialization)) return false
        required.addAll(closure)
        return true
    }

    /** Facts may grow after a method was emitted. Never silently accept a later
     * synthetic singleton or recovered static initializer in a bridge's class. */
    fun validateGenerated(owner: String) {
        if (owner in required && !unchangedGeneratedInitialization(owner))
            throw CorePipeline.Unsupported("caller bridge class acquired initialization effects: $owner")
    }

    private fun discover(): Set<String>? {
        val metaType = hubs.metadataObjectType()
        val hubSize = hubs.fixedFieldsSize(metaType)?.takeIf { it in 8..4096 } ?: return null
        val size = hubs.instanceSize(INFO)?.takeIf { it in 12..4096 } ?: return null
        val stateSize = hubs.instanceSize(STATE)?.takeIf { it in 8..4096 } ?: return null
        val heapBase = binary.getHeapBaseOffset()
        val heapSize = binary.svmHeapSize.takeIf { it in 1..Int.MAX_VALUE.toLong() } ?: return null
        val heapEnd = heapBase + heapSize
        val heap = ByteBuffer.wrap(binary.readHeapBytes(heapBase, heapSize.toInt())).order(ByteOrder.LITTLE_ENDIAN)
        fun bounds(offset: Long, bytes: Int) = offset >= heapBase && offset <= heapEnd - bytes
        fun idx(offset: Long) = (offset - heapBase).toInt()
        fun ref(offset: Long): Long? = if (bounds(offset, 4))
            (heap.getInt(idx(offset)).toLong() and 0xffffffffL) * 8 else null
        fun type(offset: Long?): String? = offset?.takeIf { it >= heapBase && bounds(it, 4) }?.let {
            hubs.hubOfHeader(heap.getInt(idx(it)).toLong() and 0xffffffffL)?.name
        }
        val candidates = (4..hubSize - 4 step 4).mapNotNull { slot ->
            val records = linkedSetOf<Long>()
            for (hub in hubs.allHubs()) {
                val base = hubs.metadataObjectOf(hub.offset) ?: return@mapNotNull null
                val info = ref(base + slot) ?: return@mapNotNull null
                if (info == 0L) continue
                if (type(info) != INFO || !bounds(info, size)) return@mapNotNull null
                records.add(info)
            }
            if (records.size < 2) null else slot to records
        }
        val (infoSlot, infos) = candidates.singleOrNull() ?: return null
        val flagSlot = InitializerFlagReader.discover(binary, infoSlot, size, hubs.companionFieldOffset) ?: return null
        if (infos.any { heap.get(idx(it + flagSlot)).toInt() !in 0..1 }) return null
        val stateSlot = (4..size - 4 step 4).filter { slot ->
            infos.all { type(ref(it + slot)) == STATE }
        }.singleOrNull() ?: return null
        val stateNames = hashMapOf<Long, String?>()
        fun stateName(state: Long): String? = stateNames.getOrPut(state) {
            if (!bounds(state, stateSize)) return@getOrPut null
            (4..stateSize - 4 step 4).mapNotNull { slot ->
                val value = ref(state + slot) ?: return@mapNotNull null
                if (type(value) != "java.lang.String") return@mapNotNull null
                (binary.getInstanceFromHeap(value)?.value as? StringInstanceInfo)?.value
            }.singleOrNull()
        }
        val full = infos.filter { stateName(ref(it + stateSlot) ?: return null) == "FullyInitialized" }
        val records = full.associateWith { info -> ByteArray(size) { heap.get(idx(info) + it) } }
        val noInitializer = ClassInitializerStates.withoutInitializer(records, stateSlot, flagSlot) ?: return null
        return hubs.allHubs().filter { hubs.metadataObjectOf(it.offset)?.let { b -> ref(b + infoSlot) } == noInitializer }.mapTo(hashSetOf()) { it.name }
    }

    companion object {
        private const val INFO = "com.oracle.svm.core.classinitialization.ClassInitializationInfo"
        private const val STATE = "$INFO\$InitState"
        private val cache = java.util.WeakHashMap<BinaryFile, ClassInitializationAbsence>()
        fun of(binary: BinaryFile): ClassInitializationAbsence = synchronized(cache) {
            cache.getOrPut(binary) { ClassInitializationAbsence(binary) }
        }
    }
}
