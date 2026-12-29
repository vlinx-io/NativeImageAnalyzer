package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer

/**
 * 镜像堆里的 DynamicHub：每个类一个，记着父类、接口、布局编码(实例大小/接口/抽象)、修饰符，
 * 以及内联在 hub 对象里的 vtable(方法入口的绝对地址)。
 *
 * 布局编码与修饰符字段在 hub 里的偏移随版本变化，用 JDK 里几个类的已知值探测：
 * 编码上 Runnable 是接口(2)、Number 是抽象类(3)、Object/String 是实例大小(>3)；
 * 修饰符上 Object=public、String=public final、Runnable=public abstract interface、Number=public abstract。
 * 探测不出就不提供这两项(调用方按认不出处理)。
 */
internal class Hubs private constructor(private val binary: BinaryFile) {
    data class Hub(val offset: Long, val name: String, val superName: String?, val interfaces: List<String>)

    private val types: Map<String, TypeHierarchyAnalyzer.TypeInfo>
    private val byName: Map<String, Hub>
    private val byOffset: Map<Long, Hub>
    val companionFieldOffset: Int
    private val layoutOffset: Int?
    private val modifiersOffset: Int?
    private val modifiersOnCompanion: Boolean

    init {
        val analyzer = TypeHierarchyAnalyzer(binary)
        types = try { analyzer.analyze() } catch (t: Throwable) { emptyMap() }
        companionFieldOffset = analyzer.companionFieldOffset
        byName = analyzer.hubOffsets.mapNotNull { (name, off) ->
            val info = types[name] ?: return@mapNotNull null
            name to Hub(off, name, info.superClassName, info.interfaces)
        }.toMap()
        byOffset = byName.values.associateBy { it.offset }
        layoutOffset = probe(mapOf("java.lang.Runnable" to { v: Int -> v == 2 }, "java.lang.Number" to { v: Int -> v == 3 },
            "java.lang.Object" to { v: Int -> v > 3 && v < 0x10000 }, "java.lang.String" to { v: Int -> v > 3 && v < 0x10000 }))
        val modExpect = mapOf("java.lang.Object" to { v: Int -> v == 0x1 }, "java.lang.String" to { v: Int -> v == 0x11 },
            "java.lang.Runnable" to { v: Int -> v == 0x601 }, "java.lang.Number" to { v: Int -> v == 0x401 })
        val directMod = probe(modExpect)
        if (directMod != null) {
            modifiersOffset = directMod
            modifiersOnCompanion = false
        } else if (companionFieldOffset > 0) {
            modifiersOffset = probeOnCompanion(modExpect)
            modifiersOnCompanion = modifiersOffset != null
        } else {
            modifiersOffset = null
            modifiersOnCompanion = false
        }
        if (System.getenv("NIA_HUB_DEBUG") == "1") io.vlinx.logging.Logger.INFO("hubs: ${byName.size} companion@$companionFieldOffset layout@$layoutOffset modifiers@$modifiersOffset(companion=$modifiersOnCompanion)")
    }

    /** GraalVM 25+ DynamicHub.companion 对象偏移；GraalVM 21 返回 null */
    fun companionOf(hubOffset: Long): Long? {
        if (companionFieldOffset <= 0) return null
        return binary.readHeapReference(hubOffset, companionFieldOffset.toLong())
    }

    /** 存放冷元数据（superHub/interfaces/module/modifiers/classInitializationInfo/reflectionMetadata）的对象偏移 */
    fun metadataObjectOf(hubOffset: Long): Long? =
        if (companionFieldOffset > 0) companionOf(hubOffset) else hubOffset

    /** 冷元数据承载对象的类名（GraalVM 21: java.lang.Class；GraalVM 25+: DynamicHubCompanion） */
    fun metadataObjectType(): String =
        if (companionFieldOffset > 0) TypeHierarchyAnalyzer.COMPANION_CLASS_NAME else "java.lang.Class"

    /** 4 字节对齐的 int 字段里，唯一一个在所有已知类上都满足条件的偏移 */
    private fun probe(expect: Map<String, (Int) -> Boolean>): Int? {
        val hubs = expect.keys.map { byName[it] ?: return null }
        val found = (8 until 0x80 step 4).filter { off ->
            hubs.all { h -> readInt(h.offset + off)?.let { v -> expect.getValue(h.name)(v) } == true }
        }
        return found.singleOrNull()
    }

    private fun probeOnCompanion(expect: Map<String, (Int) -> Boolean>): Int? {
        val companions = expect.keys.map { name ->
            val h = byName[name] ?: return null
            val comp = companionOf(h.offset) ?: return null
            name to comp
        }
        val found = (4 until 0xc0 step 4).filter { off ->
            companions.all { (name, comp) -> readInt(comp + off)?.let { v -> expect.getValue(name)(v) } == true }
        }
        return found.singleOrNull()
    }

    /** 按精确地址读(readIntFromHeap 会清掉对象引用的低位标志，不能用来读字段) */
    private fun readInt(off: Long): Int? = try { java.nio.ByteBuffer.wrap(binary.readHeapBytes(off, 4)).order(java.nio.ByteOrder.LITTLE_ENDIAN).int } catch (t: Throwable) { null }
    private fun readLong(off: Long): Long? = try { java.nio.ByteBuffer.wrap(binary.readHeapBytes(off, 8)).order(java.nio.ByteOrder.LITTLE_ENDIAN).long } catch (t: Throwable) { null }

    fun hub(name: String): Hub? = byName[name]
    fun allHubs(): Collection<Hub> = byName.values
    fun hubAt(offset: Long): Hub? = byOffset[offset]
    /** 对象头里的类型字(压缩、带低位标志)解码出的 hub */
    fun hubOfHeader(word: Long): Hub? = byOffset[((word and 0xffffffffL) ushr 5) shl 3]

    private fun layout(name: String): Int? = layoutOffset?.let { o -> byName[name]?.let { readInt(it.offset + o) } }
    fun modifiers(name: String): Int? = modifiersOffset?.let { o ->
        val hub = byName[name] ?: return@let null
        val base = if (modifiersOnCompanion) companionOf(hub.offset) ?: return@let null else hub.offset
        readInt(base + o)
    }
    fun isInterface(name: String): Boolean? = layout(name)?.let { it == 2 }
    fun isAbstract(name: String): Boolean? = layout(name)?.let { it == 3 }
    /** 普通实例类的对象大小；接口、抽象类、数组返回 null */
    fun instanceSize(name: String): Int? = layout(name)?.takeIf { it > 3 }

    /** A hybrid hub has fixed fields followed by its inline vtable. Its
     * LayoutEncoding gives that boundary, not a pure-instance allocation size. */
    fun fixedFieldsSize(name: String): Int? = layout(name)?.let(::fixedFieldsSizeForLayout)

    /** LayoutEncoding array base/index scale, read from the actual allocation hub. */
    fun arrayContentSize(hubOffset: Long, length: Long): Long? {
        if (length !in 0..Int.MAX_VALUE.toLong()) return null
        val encoding = layoutOffset?.let { readInt(hubOffset + it) } ?: return null
        if ((encoding ushr 29) !in setOf(5, 7)) return null // pure object/primitive array
        val shift = encoding and 0xff
        val base = (encoding ushr 8) and 0xfff
        if (shift !in 0..3 || base < 8) return null
        return base.toLong() + (length shl shift)
    }

    private val interiorUserInstances = HashMap<Long, Pair<Long, String>?>()
    private val userLayouts: Map<Long, Pair<String, Int>> by lazy {
        allHubs().filter { isUser(it.name) }.mapNotNull { h ->
            instanceSize(h.name)?.let { h.offset to (h.name to it) }
        }.toMap()
    }
    private val maxUserInstanceSize: Int by lazy { userLayouts.values.maxOfOrNull { it.second } ?: 0 }

    /** A folded heap address may point inside an ordinary user instance. Check every
     * possible aligned start allowed by user layouts; ambiguous candidates are rejected. */
    fun containingUserInstance(offset: Long): Pair<Long, String>? = synchronized(interiorUserInstances) {
        if (interiorUserInstances.containsKey(offset)) return@synchronized interiorUserInstances[offset]
        val layouts = userLayouts
        val maxSize = maxUserInstanceSize
        if (maxSize <= 0) return@synchronized null
        val candidates = ArrayList<Pair<Long, String>>()
        var start = (offset - 4) and 7L.inv()
        val lower = maxOf(binary.getHeapBaseOffset(), offset - maxSize + 1)
        while (start >= lower) {
            val header = readInt(start)?.toLong()?.and(0xffffffffL)
            val layout = header?.let { layouts[(it ushr 5) shl 3] }
            if (layout != null && offset < start + layout.second && binary.heapObjectClassName(start) == layout.first)
                candidates.add(start to layout.first)
            start -= 8
        }
        candidates.singleOrNull().also { interiorUserInstances[offset] = it }
    }

    /** a 是否是 b 的子类型(含自身，以及 JLS §4.10.3 引用数组协变) */
    fun isSubtype(a: String, b: String): Boolean {
        if (a == b || b == "java.lang.Object") return true
        if (a.startsWith("[") && b.startsWith("[")) {
            val ca = arrayComponentType(a)
            val cb = arrayComponentType(b)
            if (ca != null && cb != null) return isSubtype(ca, cb)
        }
        if (a.endsWith("[]") && b.endsWith("[]")) {
            val ca = a.dropLast(2)
            val cb = b.dropLast(2)
            if (ca !in ProgramFacts.PRIMITIVE && cb !in ProgramFacts.PRIMITIVE) return isSubtype(ca, cb)
        }
        return b in ancestors(a)
    }

    private fun arrayComponentType(desc: String): String? {
        if (!desc.startsWith("[")) return null
        val rest = desc.substring(1)
        return when {
            rest.startsWith("[") -> rest
            rest.startsWith("L") && rest.endsWith(";") -> rest.substring(1, rest.length - 1).replace('/', '.')
            else -> null
        }
    }

    // 镜像类型关系不可变。复用每个类型的传递闭包，避免虚方法分组反复遍历整张类型图。
    private val ancestorCache = HashMap<String, Set<String>>()
    private fun ancestors(a: String): Set<String> = ancestorCache.getOrPut(a) {
        val seen = HashSet<String>(); val todo = ArrayDeque(listOf(a))
        while (todo.isNotEmpty()) {
            val t = todo.removeFirst(); if (!seen.add(t)) continue
            val h = byName[t] ?: continue
            h.superName?.let(todo::add); todo.addAll(h.interfaces)
        }
        seen
    }

    private val interfaceCache = HashMap<String, Set<String>>()
    fun interfacesOf(name: String): Set<String> = interfaceCache.getOrPut(name) {
        ancestors(name).filterTo(HashSet()) { isInterface(it) == true }
    }

    /** 所有是 name 子类型的类(含自身) */
    private val subtypeCache = HashMap<String, List<Hub>>()
    fun subtypes(name: String): List<Hub> = subtypeCache.getOrPut(name) {
        byName.values.filter { isSubtype(it.name, name) }
    }

    /** 父类链(自身在前) */
    fun superChain(name: String): List<String> {
        val out = ArrayList<String>(); var t: String? = name
        while (t != null && t !in out) { out.add(t); t = byName[t]?.superName }
        return out
    }

    /** 最近公共父类型：先找共同的父类，只在都实现同一个接口且父类只到 Object 时取那个接口 */
    fun commonSupertype(ts: Collection<String>): String? {
        return ReferenceJoins.common(ts, ::isSubtype, ::superChain, ::interfacesOf)
    }

    /**
     * hub 内联 vtable 在字节偏移 off 处的方法入口；越出 vtable 或不是已映射的方法入口返回 null。
     * vtable 是 hub 的混合数组部分：长度在数组长度字段(+4)，起点对所有 hub 相同，
     * 用 Object 与 String 的 vtable(每项都必须是方法入口)探测。
     */
    fun vtableEntry(hub: Hub, off: Long): Long? {
        val base = vtableBase ?: return null
        val len = readInt(hub.offset + 4) ?: return null
        if (off < base || (off - base) % 8 != 0L || (off - base) / 8 >= len) return null
        return methodAt(hub.offset + off)
    }

    private val vtableCache = HashMap<Long, Map<Long, Long>>()

    /** vtable 全部表项(去掉无效入口) */
    fun vtable(hub: Hub): Map<Long, Long> = synchronized(vtableCache) {
        vtableCache.getOrPut(hub.offset) {
            val base = vtableBase ?: return@getOrPut emptyMap()
            val len = readInt(hub.offset + 4) ?: return@getOrPut emptyMap()
            (0 until len).mapNotNull { i -> methodAt(hub.offset + base + 8L * i)?.let { base + 8L * i to it } }.toMap()
        }
    }

    /** Reverse index: target method address -> list of (hub, vtableOffset) holding that target. */
    private val vtableHoldersByTarget: Map<Long, List<Pair<Hub, Long>>> by lazy {
        val map = HashMap<Long, ArrayList<Pair<Hub, Long>>>()
        for (h in allHubs()) {
            for ((off, m) in vtable(h)) {
                map.getOrPut(m) { ArrayList(2) }.add(h to off)
            }
        }
        map
    }

    /** Forward index: vtableOffset -> list of (hub, methodAddress) for user-class methods at that offset. */
    private val vtableEntriesByOffset: Map<Long, List<Pair<Hub, Long>>> by lazy {
        val map = HashMap<Long, ArrayList<Pair<Hub, Long>>>()
        for (h in allHubs()) {
            for ((off, m) in vtable(h)) {
                map.getOrPut(off) { ArrayList(4) }.add(h to m)
            }
        }
        map
    }

    fun vtableHolders(target: Long): List<Pair<Hub, Long>> = vtableHoldersByTarget[target].orEmpty()

    fun vtableAtOffset(off: Long): List<Pair<Hub, Long>> = vtableEntriesByOffset[off].orEmpty()

    private fun methodAt(off: Long): Long? = binary.readHeapCodePointer(off, 0)?.takeIf { binary.svmMapping().getMethodInfo(it)?.address == it }

    private val vtableBase: Long? by lazy {
        // Object 的 vtable 每项都是方法入口；其他类的 vtable 第 0 项与 Object 的相同(无效入口的处理桩)
        val obj = byName["java.lang.Object"] ?: return@lazy null
        val others = listOf("java.lang.String").mapNotNull { byName[it] }
        val len = readInt(obj.offset + 4) ?: return@lazy null
        if (len !in 1..4096) return@lazy null
        val found = (8L until 0x100L step 8).filter { base ->
            (0 until len).all { i -> methodAt(obj.offset + base + 8L * i) != null } &&
                others.all { h -> methodAt(h.offset + base) == methodAt(obj.offset + base) }
        }
        if (System.getenv("NIA_HUB_DEBUG") == "1") io.vlinx.logging.Logger.INFO("vtable base candidates $found (Object len $len, first ${(0 until len).map { methodAt(obj.offset + 0x80 + 8L * it) }}, others ${others.map { methodAt(it.offset + 0x80) }})")
        found.singleOrNull()
    }

    private fun readShort(off: Long): Int? = try { java.nio.ByteBuffer.wrap(binary.readHeapBytes(off, 2)).order(java.nio.ByteOrder.LITTLE_ENDIAN).short.toInt() and 0xffff } catch (t: Throwable) { null }

    /**
     * 按类型检查槽的检查：(hub 上偏移 slotOffset 处的 u16 - start) 无符号小于 range 即通过。
     * 不去解读 hub 里 start/range/slot 字段的布局，而是对镜像里全部 hub 实际求一遍这个检查：
     * 通过的集合恰好是某个类型 T 的全部子类型(含自身)时，这个检查就是 instanceof T。
     */
    fun typeCheckTarget(slotOffset: Long, start: Int, range: Int): String? {
        val passing = byName.values.filter { h ->
            val id = readShort(h.offset + slotOffset) ?: return null
            Integer.compareUnsigned(id - start, range) < 0
        }.map { it.name }.toSet()
        if (passing.isEmpty()) return null
        val top = passing.filter { t -> passing.all { isSubtype(it, t) } }.singleOrNull() ?: return null
        return top.takeIf { byName.values.filter { h -> isSubtype(h.name, top) }.map { it.name }.toSet() == passing }
    }

    /** 出现在某个 hub 的 vtable 里的方法：它们是实例方法(虚方法) */
    val virtualMethods: Set<Long> by lazy { byName.values.flatMap { vtable(it).values }.toSet() }

    /** 用户程序的类：JDK 类文件里没有、也不是镜像运行时自己的类 */
    private val userClassCache = HashMap<String, Boolean>()
    fun isUser(name: String): Boolean = userClassCache.getOrPut(name) { classifyUser(name) }

    /** Positive platform ownership evidence for source selection. An unknown
     * hub or missing matching JDK is not evidence that a user class is internal. */
    private val platformClassCache = HashMap<String, Boolean>()
    fun isPlatformClass(name: String): Boolean = platformClassCache.getOrPut(name) {
        val hub = byName[name] ?: return@getOrPut false
        val jdk = PlatformJdk.homeFor(binary) ?: return@getOrPut false
        if (io.vlinx.image.analyzer.codegen.PlatformMethodLines.hasClassInJdk(name, jdk)) return@getOrPut true
        if (LambdaNames.isLambda(name) &&
            io.vlinx.image.analyzer.codegen.PlatformMethodLines.hasClassInJdk(LambdaNames.hostOf(name), jdk)) return@getOrPut true
        if (modifiers(name)?.and(0x1000) != 0x1000) return@getOrPut false
        val module = moduleField?.let { f -> metadataObjectOf(hub.offset)?.let { binary.readHeapReference(it, f) } } ?: return@getOrPut false
        module in platformModules
    }

    // Class.getModule can be entirely inlined. Locate its storage by the one
    // bounded Class/DynamicHubCompanion field whose non-null values all have the Module hub.
    private val moduleField: Long? by lazy {
        val moduleHub = byName["java.lang.Module"] ?: return@lazy null
        val size = fixedFieldsSize(metadataObjectType())?.takeIf { it in 8..512 } ?: return@lazy null
        (4L..size.toLong() - 4L step 4).filter { offset ->
            val identities = hashSetOf<Long>()
            byName.values.all { hub ->
                val base = metadataObjectOf(hub.offset) ?: return@all false
                val word = readInt(base + offset) ?: return@all false
                if (word == 0) return@all true
                val reference = (word.toLong() and 0xffffffffL) * 8
                val header = binary.readHeapWord(reference, 0)?.toLong() ?: return@all false
                if (hubOfHeader(header)?.offset != moduleHub.offset) return@all false
                identities.add(reference)
                true
            } && identities.size >= 2
        }.singleOrNull()
    }

    private val platformModules: Set<Long> by lazy {
        val field = moduleField ?: return@lazy emptySet()
        val jdk = PlatformJdk.homeFor(binary) ?: return@lazy emptySet()
        val members = byName.values.mapNotNull { hub ->
            // Primitive and array Class objects do not provide class-file anchors.
            if (hub.name.startsWith("[") || hub.name.endsWith("[]") ||
                hub.superName == null && isInterface(hub.name) != true) return@mapNotNull null
            val base = metadataObjectOf(hub.offset) ?: return@mapNotNull null
            val module = binary.readHeapReference(base, field) ?: return@mapNotNull null
            val flags = modifiers(hub.name)
                ?: return@mapNotNull PlatformModuleOwners.Member(module, false, false)
            val synthetic = flags and 0x1000 != 0
            PlatformModuleOwners.Member(module, synthetic, !synthetic &&
                io.vlinx.image.analyzer.codegen.PlatformMethodLines.hasClassInJdk(hub.name, jdk))
        }
        PlatformModuleOwners.infer(members).also {
            if (System.getenv("NIA_HUB_DEBUG") == "1")
                io.vlinx.logging.Logger.INFO("hubs: platform modules at ${metadataObjectType()}+$field: $it")
        }
    }

    private fun classifyUser(name: String): Boolean {
        if (name.startsWith("[") || RUNTIME.any { name.startsWith(it) }) return false
        val h = byName[name] ?: return false
        if (h.superName == null && isInterface(name) != true) return false   // 基本类型的 Class
        val jdk = PlatformJdk.homeFor(binary)
        val inJdk = if (jdk != null) io.vlinx.image.analyzer.codegen.PlatformMethodLines.hasClassInJdk(name, jdk)
            else io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(name).isNotEmpty()
        if (inJdk) return false
        // A generated platform callback has no matching class file. Its actual
        // module may still prove ownership. A module containing an ordinary
        // non-platform class is deliberately not accepted as a platform module.
        if (modifiers(name)?.and(0x1000) == 0x1000) {
            val module = moduleField?.let { f -> metadataObjectOf(h.offset)?.let { binary.readHeapReference(it, f) } }
            if (module != null && module in platformModules) {
                if (System.getenv("NIA_HUB_DEBUG") == "1")
                    io.vlinx.logging.Logger.INFO("hubs: platform synthetic $name module=$module")
                return false
            }
        }
        return true
    }

    companion object {
        internal fun fixedFieldsSizeForLayout(encoding: Int): Int? = when {
            encoding > 3 -> encoding
            (encoding ushr 29) in setOf(4, 6) && encoding and 0xff in 0..3 ->
                ((encoding ushr 8) and 0xfff).takeIf { it >= 8 }
            else -> null
        }
        private val RUNTIME = listOf("java.", "javax.", "jdk.", "sun.", "com.sun.", "com.oracle.svm.", "com.oracle.graal.", "com.oracle.truffle.", "org.graalvm.")
        private val cache = java.util.WeakHashMap<BinaryFile, Hubs>()
        fun of(binary: BinaryFile): Hubs = synchronized(cache) { cache.getOrPut(binary) { Hubs(binary) } }
    }
}
