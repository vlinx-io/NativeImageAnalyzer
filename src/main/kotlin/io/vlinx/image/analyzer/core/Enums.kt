package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/**
 * 用户枚举。构建时创建的常量从镜像读取，运行时常量由原生构造写入登记；每个实例里有 JDK Enum 的
 * name(指向字符串的压缩引用)与 ordinal(0..n-1 各一次)。这两个字段的偏移按堆里的实例定：
 * 所有常量上都指向字符串的最低偏移是 name，取值恰好是 0..n-1 的一个排列的最低偏移是 ordinal。
 * 认不出就当不是枚举处理。
 */
internal class Enums private constructor(private val binary: BinaryFile) {
    data class Constant(val offset: Long, val name: String, val ordinal: Int, val runtimeType: String)
    data class Info(val type: String, val constants: List<Constant>, val nameOffset: Long, val ordinalOffset: Long,
                    val commonInstanceSize: Int, val runtime: Boolean = false)

    private val hubs = Hubs.of(binary)
    private val infos = HashMap<String, Info?>()
    private val runtimeInfos = HashMap<String, Info>()

    fun registerRuntime(info: Info) {
        require(info.runtime)
        val old = runtimeInfos.putIfAbsent(info.type, info)
        if (old != null && old != info) throw CorePipeline.Unsupported("inconsistent runtime enum: ${info.type}")
    }

    /** The pinned SVM state enum has no additional instance fields. Probe its actual image layout. */
    fun baseLayout(): Pair<Long, Long>? = info(STATE)?.let { it.nameOffset to it.ordinalOffset }

    fun runtimeAliases(): Map<String, String> = runtimeInfos.values.flatMap { info ->
        info.constants.filter { it.runtimeType != info.type }.map { it.runtimeType to info.type }
    }.toMap()

    fun aliases(): Map<String, String> = (infos.values.filterNotNull() + runtimeInfos.values)
        .filter { hubs.isUser(it.type) }.flatMap { info ->
            info.constants.filter { it.runtimeType != info.type }.map { it.runtimeType to info.type }
        }.toMap()

    fun initializerHolder(type: String): String = "nia\$Initialization_" +
        (hubs.hub(type)?.offset ?: throw CorePipeline.Unsupported("unknown enum subclass: $type")).toString(16)

    fun fieldName(receiver: String, offset: Long, typeHint: String? = null): String {
        val resolved = ProgramFacts.of(binary).field(receiver, offset)
        val owner = resolved?.first ?: receiver
        val type = typeHint ?: resolved?.second
        val declaration = declarationOf(owner)
        if (declaration != null && declaration != owner && info(declaration) != null)
            return "nia\$field_${hubs.hub(owner)!!.offset.toString(16)}_${offset.toString(16)}"
        if (type != null) {
            EncodedReflectionSignatures.of(binary).fieldName(owner, offset, type)?.let { return it }
        }
        return ProgramFacts.fieldName(offset)
    }


    /** 常量专属方法的匿名子类也属于其 Enum 直接子类所声明的枚举。 */
    fun declarationOf(type: String): String? = imageDeclaration(type)?.takeIf(hubs::isUser)

    private fun imageDeclaration(type: String): String? = hubs.superChain(type)
        .firstOrNull { hubs.hub(it)?.superName == "java.lang.Enum" && (hubs.isUser(it) || it == STATE) }

    /** 类型 → 堆里它的实例偏移(只为用户枚举扫描) */
    private val instances: Map<String, List<Long>> by lazy {
        val wanted = hubs.allHubs().mapNotNull { h -> imageDeclaration(h.name)?.let { h.offset to (h to it) } }.toMap()
        val out = HashMap<String, MutableList<Long>>()
        if (wanted.isEmpty()) return@lazy out
        val size = binary.getHeapEndOffset()
        val chunk = 1 shl 20
        var at = binary.getHeapBaseOffset()
        while (at < size) {
            val len = minOf(chunk.toLong(), size - at).toInt() and 7.inv()
            if (len <= 0) break
            val data = try { binary.readHeapBytes(at, len) } catch (t: Throwable) { break }
            var i = 0
            while (i + 4 <= len) {
                val v = (data[i].toLong() and 0xff) or ((data[i + 1].toLong() and 0xff) shl 8) or
                    ((data[i + 2].toLong() and 0xff) shl 16) or ((data[i + 3].toLong() and 0xff) shl 24)
                val hub = ((v and 0xffffffffL) ushr 5) shl 3
                wanted[hub]?.let { (h, owner) -> if (binary.heapObjectClassName(at + i) == h.name) out.getOrPut(owner) { ArrayList() }.add(at + i) }
                i += 8
            }
            at += len
        }
        out
    }

    private fun int(off: Long): Int? = try { java.nio.ByteBuffer.wrap(binary.readHeapBytes(off, 4)).order(java.nio.ByteOrder.LITTLE_ENDIAN).int } catch (t: Throwable) { null }

    private fun string(off: Long): String? {
        val raw = int(off)?.toLong()?.and(0xffffffffL) ?: return null
        if (raw == 0L) return null
        val target = raw * 8
        if (target < binary.getHeapBaseOffset() || target >= binary.getHeapEndOffset()) return null
        if (binary.heapObjectClassName(target) != "java.lang.String") return null
        return (binary.getInstanceFromHeap(target)?.value as? StringInstanceInfo)?.value
    }

    fun info(type: String): Info? = synchronized(infos) {
        runtimeInfos[type]?.let { return it }
        if (infos.containsKey(type)) return infos[type]
        val computed = compute(type)
        infos[type] = computed
        computed
    }

    private fun compute(type: String): Info? {
        if (hubs.hub(type)?.superName != "java.lang.Enum" || (!hubs.isUser(type) && type != STATE)) return null
        val objs = instances[type]?.distinct() ?: return null
        if (objs.isEmpty()) return null
        // 有抽象方法的枚举本身是抽象类，布局大小取所有实际常量子类都具有的前缀。
        val sizes = objs.map { off -> binary.heapObjectClassName(off)?.let(hubs::instanceSize) ?: return null }
        val size = sizes.minOrNull() ?: return null
        val nameOff = (4L until size step 4).firstOrNull { o -> objs.all { string(it + o) != null } } ?: return null
        val ordOff = (4L until size step 4).firstOrNull { o -> o != nameOff && objs.map { int(it + o) }.toSet() == (0 until objs.size).toSet() } ?: return null
        val consts = objs.map { Constant(it, string(it + nameOff)!!, int(it + ordOff)!!, binary.heapObjectClassName(it) ?: return null) }.sortedBy { it.ordinal }
        if (consts.map { it.name }.toSet().size != consts.size || consts.any { !it.name.matches(Regex("[A-Za-z_$][A-Za-z0-9_$]*")) }) return null
        return Info(type, consts, nameOff, ordOff, size)
    }

    /** 堆偏移处的对象若是某个用户枚举、运行时依赖枚举或 JDK 平台枚举的常量：(类型, 常量) */
    fun constantAt(offset: Long): Pair<String, Constant>? {
        val cls = binary.heapObjectClassName(offset) ?: return null
        val type = declarationOf(cls)?.takeUnless { RuntimeDependencies.contains(binary, it) }
        if (type != null) {
            val info = info(type) ?: return null
            return info.constants.firstOrNull { it.offset == offset }?.let { type to it }
        }
        // External enum constant (JDK platform enum or verified RuntimeDependencies enum,
        // including anonymous constant-specific subclasses like `java.util.concurrent.TimeUnit$4`).
        val externalEnumType = hubs.superChain(cls).firstOrNull { cand ->
            hubs.hub(cand)?.superName == "java.lang.Enum" && (!hubs.isUser(cand) || RuntimeDependencies.contains(binary, cand))
        } ?: return null
        val size = hubs.instanceSize(cls) ?: return null
        if (size < 12) return null
        // `java.lang.Enum` declares `name: String` and `ordinal: int` in its base prefix [4..12).
        val layoutCandidates = baseLayout()
            ?.takeIf { (n, o) -> n in setOf(4L, 8L) && o in setOf(4L, 8L) && n != o }
            ?.let(::listOf)
            ?: listOf(4L to 8L, 8L to 4L)
        if (RuntimeDependencies.contains(binary, externalEnumType)) {
            if (!RuntimeDependencies.isPublicClass(binary, externalEnumType) ||
                !RuntimeDependencies.isSourceAccessible(binary, "nia\$foreign.Caller", externalEnumType) ||
                RuntimeDependencies.superClass(binary, externalEnumType) != "java.lang.Enum"
            ) return null
            val expectedDesc = "L${externalEnumType.replace('.', '/')};"
            val enumFields = RuntimeDependencies.fields(binary, externalEnumType)
                ?.filter { (it.access and 0x4019) == 0x4019 && it.descriptor == expectedDesc }
                ?: return null
            if (enumFields.isEmpty()) return null
            for ((nameOff, ordOff) in layoutCandidates) {
                val nameStr = string(offset + nameOff)?.takeIf { it.isNotBlank() } ?: continue
                val ord = int(offset + ordOff) ?: continue
                if (ord in enumFields.indices && enumFields.any { it.name == nameStr }) {
                    return externalEnumType to Constant(offset, nameStr, ord, cls)
                }
            }
            return null
        }
        val jCls = runCatching { Class.forName(externalEnumType, false, ClassLoader.getPlatformClassLoader()) }.getOrNull() ?: return null
        if (!jCls.isEnum || !java.lang.reflect.Modifier.isPublic(jCls.modifiers)) return null
        val enumConsts = jCls.enumConstants ?: return null
        for ((nameOff, ordOff) in layoutCandidates) {
            val nameStr = string(offset + nameOff) ?: continue
            val ord = int(offset + ordOff) ?: continue
            if (ord in enumConsts.indices && (enumConsts[ord] as Enum<*>).name == nameStr) {
                return externalEnumType to Constant(offset, nameStr, ord, cls)
            }
        }
        return null
    }

    /** Constant-folded field addresses still refer to the live enum instance, not its initial field value. */
    fun containing(offset: Long): Constant? {
        for (type in instances.keys.filter(hubs::isUser)) {
            val info = info(type) ?: continue
            for (constant in info.constants) {
                val size = hubs.instanceSize(constant.runtimeType) ?: continue
                if (offset >= constant.offset + 4 && offset < constant.offset + size) return constant
            }
        }
        return null
    }

    companion object {
        private const val STATE = "com.oracle.svm.core.classinitialization.ClassInitializationInfo\$InitState"
        private val cache = java.util.WeakHashMap<BinaryFile, Enums>()
        fun of(binary: BinaryFile): Enums = synchronized(cache) { cache.getOrPut(binary) { Enums(binary) } }
    }
}
