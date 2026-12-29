package io.vlinx.image.analyzer.meta.svm

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.util.LEByteUtils
import io.vlinx.logging.Logger


/**
 * 类型层次分析器 - 从 .svm_heap 中的 DynamicHub 对象重建类继承关系
 *
 * GraalVM NativeImage 在堆中为每个类创建一个 DynamicHub 对象。
 * DynamicHub 包含 superHub（父类引用）和 interfaceHubs（接口数组引用）字段。
 * 这些字段的偏移量随版本变化，需要动态探测。
 *
 * 探测策略：
 * 1. 扫描堆找出所有 DynamicHub 实例（hub 类名 = "java.lang.Class"）
 * 2. 利用已知继承关系（String extends Object, Exception extends Throwable）探测 superHub 字段偏移
 * 3. 利用已知接口实现（String implements Serializable, Comparable, CharSequence）探测 interfaceHubs 字段偏移
 * 4. 用探测出的偏移批量读取所有类的继承信息
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class TypeHierarchyAnalyzer(private val binaryFile: BinaryFile) {

    data class TypeInfo(
        val className: String,
        val superClassName: String?,
        val interfaces: List<String>
    )

    private val heapBase = binaryFile.svmHeapAddr - binaryFile.getHeapBaseOffset()

    /** hubOffset → 该 hub 代表的类名 */
    private val hubMap = mutableMapOf<Long, String>()

    /** 类名 → hubOffset */
    private val classToHub = mutableMapOf<String, Long>()

    /** 类名 → hubOffset(analyze 之后可用) */
    val hubOffsets: Map<String, Long> get() = classToHub

    /** 探测到的 DynamicHub.companion 字段偏移（GraalVM 25+，GraalVM 21 为 -1） */
    var companionFieldOffset: Int = -1
        private set

    /** 探测到的 superHub 字段偏移（GraalVM 21 相对 DynamicHub，GraalVM 25+ 相对 DynamicHubCompanion） */
    private var superHubFieldOffset: Int = -1

    /** 探测到的 interfaceHubs 字段偏移（GraalVM 21 相对 DynamicHub，GraalVM 25+ 相对 DynamicHubCompanion） */
    private var interfaceHubsFieldOffset: Int = -1

    /**
     * 执行完整的类型层次分析（按 BinaryFile 缓存，避免 SpringBootDetector / Hubs / ProgramAnalyzer 重复全堆扫描）
     *
     * @return 类名 → TypeInfo 映射
     */
    fun analyze(): Map<String, TypeInfo> {
        val cached = synchronized(analysisCache) { analysisCache[binaryFile] }
        if (cached != null) {
            classToHub.clear()
            classToHub.putAll(cached.hubOffsets)
            companionFieldOffset = cached.companionFieldOffset
            return cached.hierarchy
        }
        scanDynamicHubs()
        if (hubMap.isEmpty()) {
            Logger.WARN("No DynamicHub instances found in heap")
            return emptyMap()
        }

        // Try direct DynamicHub layout first (GraalVM 21.0.2 and 21.0.12 keep superHub/interfaces/
        // modifiers/module/reflectionMetadata directly on DynamicHub even when DynamicHubCompanion exists).
        // Fall back to 2-hop DynamicHub.companion layout (GraalVM 25+) only when superHub is not on DynamicHub.
        companionFieldOffset = -1
        superHubFieldOffset = detectSuperHubOffset()
        if (superHubFieldOffset < 0) {
            val compOff = detectCompanionOffset()
            if (compOff > 0) {
                companionFieldOffset = compOff
                superHubFieldOffset = detectSuperHubOffset()
            }
        }
        if (superHubFieldOffset < 0) {
            Logger.WARN("Could not detect superHub field offset, hierarchy will be incomplete")
        }

        interfaceHubsFieldOffset = detectInterfaceHubsOffset()

        val result = buildHierarchy()
        synchronized(analysisCache) {
            analysisCache[binaryFile] = CachedAnalysis(result, HashMap(classToHub), companionFieldOffset)
        }
        return result
    }

    companion object {
        const val COMPANION_CLASS_NAME = "com.oracle.svm.core.hub.DynamicHubCompanion"
        private data class CachedAnalysis(
            val hierarchy: Map<String, TypeInfo>,
            val hubOffsets: Map<String, Long>,
            val companionFieldOffset: Int
        )
        private val analysisCache = java.util.WeakHashMap<BinaryFile, CachedAnalysis>()
    }

    private fun metadataBase(hubOffset: Long): Long? {
        if (companionFieldOffset <= 0) return hubOffset
        val ptrRaw = readFieldCompressedPtr(hubOffset, companionFieldOffset)
        if (ptrRaw == 0L) return null
        val target = ptrRaw * 8
        return target.takeIf { it >= binaryFile.getHeapBaseOffset() && it < binaryFile.getHeapEndOffset() }
    }

    private fun detectCompanionOffset(): Int {
        val objectHub = classToHub["java.lang.Object"] ?: return -1
        val stringHub = classToHub["java.lang.String"] ?: return -1
        for (fieldOff in Constants.FIRST_FIELD_OFFSET..128 step Constants.HEAP_PTR_LENGTH) {
            if (fieldOff == binaryFile.getHubNamePtrOffset()) continue
            try {
                val objRaw = readFieldCompressedPtr(objectHub, fieldOff)
                val strRaw = readFieldCompressedPtr(stringHub, fieldOff)
                if (objRaw == 0L || strRaw == 0L || objRaw == strRaw) continue
                val objTarget = objRaw * 8
                val strTarget = strRaw * 8
                if (getClassNameAtOffset(objTarget) == COMPANION_CLASS_NAME &&
                    getClassNameAtOffset(strTarget) == COMPANION_CLASS_NAME
                ) {
                    Logger.INFO("Detected DynamicHub.companion field offset: +$fieldOff (GraalVM 25+ layout)")
                    return fieldOff
                }
            } catch (_: Throwable) {
            }
        }
        return -1
    }

    // ======== 第1步：扫描所有 DynamicHub ========

    private fun scanDynamicHubs() {
        Logger.INFO("Scanning .svm_heap for DynamicHub instances...")
        val step = Constants.OBJECT_ALIGNMENT.toLong()
        var offset = binaryFile.getHeapBaseOffset()

        while (offset < binaryFile.getHeapEndOffset() - 8) {
            try {
                val className = getClassNameAtOffset(offset)
                if (className == Constants.CLASS_CLASS_NAME) {
                    // 此对象是一个 DynamicHub，读取它代表的类名
                    val representedName = readClassNameFromHub(offset)
                    if (!representedName.isNullOrBlank()) {
                        hubMap[offset] = representedName
                        classToHub[representedName] = offset
                    }
                }
            } catch (_: Throwable) {
                // 无效位置，跳过
            }
            offset += step
        }

        Logger.INFO("Found ${hubMap.size} DynamicHub instances")
    }

    // ======== 第2步：探测 superHub 字段偏移 ========

    private fun detectSuperHubOffset(): Int {
        // 策略：
        // - java.lang.Object 的 superHub 为 null
        // - java.lang.String 的 superHub 指向 java.lang.Object
        // - java.lang.Exception 的 superHub 指向 java.lang.Throwable
        // 找满足以上条件的字段偏移

        val objectHub = classToHub["java.lang.Object"] ?: run {
            Logger.WARN("java.lang.Object hub not found")
            return -1
        }
        val stringHub = classToHub["java.lang.String"] ?: run {
            Logger.WARN("java.lang.String hub not found")
            return -1
        }

        val objectMeta = metadataBase(objectHub) ?: return -1
        val stringMeta = metadataBase(stringHub) ?: return -1

        for (fieldOff in Constants.FIRST_FIELD_OFFSET..200 step Constants.HEAP_PTR_LENGTH) {
            // 跳过已知的 name 字段（仅在直接读 DynamicHub 时）
            if (companionFieldOffset <= 0 && fieldOff == binaryFile.getHubNamePtrOffset()) continue

            try {
                // String hub 的此字段是否指向 Object hub？
                val ptrRaw = readFieldCompressedPtr(stringMeta, fieldOff)
                if (ptrRaw == 0L) continue
                val targetOffset = ptrRaw * 8
                if (targetOffset != objectHub) continue

                // Object hub 的此字段应为 null
                val objFieldRaw = readFieldCompressedPtr(objectMeta, fieldOff)
                if (objFieldRaw != 0L) continue

                // 三重验证：Exception → Throwable
                val exceptionHub = classToHub["java.lang.Exception"]
                val throwableHub = classToHub["java.lang.Throwable"]
                if (exceptionHub != null && throwableHub != null) {
                    val excMeta = metadataBase(exceptionHub)
                    if (excMeta != null) {
                        val excFieldRaw = readFieldCompressedPtr(excMeta, fieldOff)
                        val excTarget = excFieldRaw * 8
                        if (excTarget == throwableHub) {
                            Logger.INFO("Detected superHub field offset: +$fieldOff (3-way verified: String→Object, Object→null, Exception→Throwable)")
                            return fieldOff
                        }
                    }
                }

                // 至少双重验证
                Logger.INFO("Detected superHub field offset: +$fieldOff (2-way verified: String→Object, Object→null)")
                return fieldOff
            } catch (_: Throwable) {
                // 此偏移不可用，继续下一个
            }
        }

        Logger.WARN("Could not detect superHub field offset in DynamicHub")
        return -1
    }

    // ======== 第3步：探测 interfaceHubs 字段偏移 ========

    private fun detectInterfaceHubsOffset(): Int {
        // 策略：String 实现了 Serializable, Comparable, CharSequence
        // 找一个字段指向 Class[] 数组，且数组内容包含已知接口

        val stringHub = classToHub["java.lang.String"] ?: return -1
        val stringMeta = metadataBase(stringHub) ?: return -1

        for (fieldOff in Constants.FIRST_FIELD_OFFSET..200 step Constants.HEAP_PTR_LENGTH) {
            // 跳过已知字段
            if (companionFieldOffset <= 0 && fieldOff == binaryFile.getHubNamePtrOffset()) continue
            if (fieldOff == superHubFieldOffset) continue

            try {
                val ptrRaw = readFieldCompressedPtr(stringMeta, fieldOff)
                if (ptrRaw == 0L) continue
                val targetOffset = ptrRaw * 8

                val targetClass = getClassNameAtOffset(targetOffset) ?: continue
                if (targetClass != "[Ljava.lang.Class;") continue

                val len = readArrayLength(targetOffset)
                if (len <= 0) continue

                // 读取数组内容，验证是否包含已知接口
                val ifNames = readClassArray(targetOffset, len)
                if (ifNames.any { it == "java.io.Serializable" || it == "java.lang.Comparable" || it == "java.lang.CharSequence" }) {
                    Logger.INFO("Detected interfaceHubs field offset: +$fieldOff (Class[$len], verified by String interfaces: $ifNames)")
                    return fieldOff
                }
            } catch (_: Throwable) {
                // 此偏移不可用
            }
        }

        Logger.WARN("Could not detect interfaceHubs field offset in DynamicHub")
        return -1
    }

    // ======== 第4步：构建层次关系 ========

    private fun buildHierarchy(): Map<String, TypeInfo> {
        val result = mutableMapOf<String, TypeInfo>()

        for ((hubOffset, className) in hubMap) {
            try {
                val metaBase = metadataBase(hubOffset)
                // 读取父类
                var superName: String? = null
                if (superHubFieldOffset > 0 && metaBase != null) {
                    val superRaw = readFieldCompressedPtr(metaBase, superHubFieldOffset)
                    if (superRaw != 0L) {
                        val superOffset = superRaw * 8
                        superName = hubMap[superOffset]
                    }
                }

                // 读取接口
                val interfaces = mutableListOf<String>()
                if (interfaceHubsFieldOffset > 0 && metaBase != null) {
                    val ifRaw = readFieldCompressedPtr(metaBase, interfaceHubsFieldOffset)
                    if (ifRaw != 0L) {
                        val ifArrayOffset = ifRaw * 8
                        val ifArrayClass = getClassNameAtOffset(ifArrayOffset)
                        if (ifArrayClass == "[Ljava.lang.Class;") {
                            val len = readArrayLength(ifArrayOffset)
                            if (len > 0) {
                                val ifNames = readClassArray(ifArrayOffset, len)
                                interfaces.addAll(ifNames.filter { it.isNotBlank() })
                            }
                        } else if (ifArrayClass == Constants.CLASS_CLASS_NAME) {
                            // DynamicHub stores a single implemented interface
                            // directly; Class[] is used only for several hubs.
                            hubMap[ifArrayOffset]?.let(interfaces::add)
                        }
                    }
                }

                result[className] = TypeInfo(className, superName, interfaces)
            } catch (_: Throwable) {
                result[className] = TypeInfo(className, null, emptyList())
            }
        }

        Logger.INFO("Built type hierarchy for ${result.size} classes")
        val withSuper = result.count { it.value.superClassName != null }
        val withInterfaces = result.count { it.value.interfaces.isNotEmpty() }
        Logger.INFO("  $withSuper classes with superclass info, $withInterfaces classes with interface info")

        return result
    }

    // ======== 低级辅助方法（堆内存读取） ========

    private fun getClassNameAtOffset(offsetInHeap: Long): String? {
        val addr = heapBase + offsetInHeap
        if (addr + Constants.HEAP_PTR_LENGTH > binaryFile.getMemorySize()) return null

        val buffer = binaryFile.readMemory(addr, Constants.HEAP_PTR_LENGTH)
        var hubOffset = LEByteUtils.toInt(buffer).toLong()
        hubOffset = hubOffset.shr(5).shl(3)

        if (hubOffset <= 0 || heapBase + hubOffset + 40 >= binaryFile.getMemorySize()) return null
        return readClassNameFromHub(hubOffset)
    }

    private fun readClassNameFromHub(hubOffset: Long): String? {
        val hubAddr = heapBase + hubOffset
        val nameFieldOff = binaryFile.getHubNamePtrOffset()
        if (hubAddr + nameFieldOff + Constants.HEAP_PTR_LENGTH > binaryFile.getMemorySize()) return null

        val nameRaw = readMemoryInt(hubAddr + nameFieldOff)
        val nameOffset = nameRaw.toLong().and(0xFFFFFFFFL) * 8
        if (nameOffset <= 0 || heapBase + nameOffset + 16 >= binaryFile.getMemorySize()) return null

        return readStringValue(nameOffset)
    }

    private fun readStringValue(stringOffsetInHeap: Long): String? {
        val strAddr = heapBase + stringOffsetInHeap
        if (strAddr + Constants.FIRST_FIELD_OFFSET + Constants.HEAP_PTR_LENGTH > binaryFile.getMemorySize()) return null

        val valueRaw = readMemoryInt(strAddr + Constants.FIRST_FIELD_OFFSET)
        val valueOffset = valueRaw.toLong().and(0xFFFFFFFFL) * 8
        if (valueOffset <= 0 || heapBase + valueOffset + 16 >= binaryFile.getMemorySize()) return null

        val valueAddr = heapBase + valueOffset
        if (valueAddr + Constants.HEAP_PTR_LENGTH + 4 > binaryFile.getMemorySize()) return null

        val len = readMemoryInt(valueAddr + Constants.HEAP_PTR_LENGTH)
        if (len < 0 || len > 10000) return null

        val dataAddr = valueAddr + Constants.HEAP_PTR_LENGTH + 4
        if (dataAddr + len > binaryFile.getMemorySize()) return null

        val data = binaryFile.readMemory(dataAddr, len)
        return String(data)
    }

    private fun readFieldCompressedPtr(objectOffset: Long, fieldRelativeOffset: Int): Long {
        val addr = heapBase + objectOffset + fieldRelativeOffset
        if (addr + Constants.HEAP_PTR_LENGTH > binaryFile.getMemorySize()) return 0
        val raw = readMemoryInt(addr)
        return raw.toLong().and(0xFFFFFFFFL)
    }

    private fun readArrayLength(arrayOffsetInHeap: Long): Int {
        val addr = heapBase + arrayOffsetInHeap + Constants.HEAP_PTR_LENGTH
        if (addr + 4 > binaryFile.getMemorySize()) return -1
        return readMemoryInt(addr)
    }

    private fun readClassArray(arrayOffsetInHeap: Long, length: Int): List<String> {
        if (length <= 0) return emptyList()
        val elementsAddr = heapBase + arrayOffsetInHeap + Constants.HEAP_PTR_LENGTH + 4

        val result = mutableListOf<String>()
        for (i in 0 until length) {
            try {
                val elemAddr = elementsAddr + i.toLong() * Constants.HEAP_PTR_LENGTH
                if (elemAddr + Constants.HEAP_PTR_LENGTH > binaryFile.getMemorySize()) break

                val elemRaw = readMemoryInt(elemAddr)
                val elemOffset = elemRaw.toLong().and(0xFFFFFFFFL) * 8

                if (elemOffset <= 0 || heapBase + elemOffset + 40 >= binaryFile.getMemorySize()) {
                    result.add("")
                    continue
                }

                val name = readClassNameFromHub(elemOffset)
                result.add(name ?: "")
            } catch (_: Throwable) {
                result.add("")
            }
        }
        return result
    }

    private fun readMemoryInt(addr: Long): Int {
        val buf = binaryFile.readMemory(addr, 4)
        return LEByteUtils.toInt(buf)
    }
}
