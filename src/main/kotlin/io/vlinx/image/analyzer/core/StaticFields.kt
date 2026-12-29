package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.util.ClassNameUtils

/**
 * 静态字段。SVM 把全部静态字段放在两个数组里(StaticFieldsSupport 单例的 staticPrimitiveFields: byte[]
 * 与 staticObjectFields: Object[])，代码里对静态字段的读写就是对 r14 + (数组内地址) 的读写。
 * 构建时已初始化的类，字段初值直接写在这两个数组里。
 *
 * 基本类型区用 byte[] 上的宽访问确认；引用区目前按精确 Object[] 布局识别。
 * 后者尚无独立所有权证明，所以常量数组还原不新增支持 Object[]，避免混用两种解释。
 * 镜像里没有字段名，按偏移命名。
 */
internal class StaticFields private constructor(private val binary: BinaryFile) {
    enum class Kind { PRIMITIVE, OBJECT }
    data class Field(val offset: Long, val kind: Kind, val name: String)

    private val debug = System.getenv("NIA_STATIC_DEBUG") == "1"

    private val locations = Locations(binary::heapObjectClassName, { binary.readIntFromHeap(it + 4).toLong() }, debug)

    fun locate(offset: Long, width: Int = 0): Field? = locations.locate(offset, width)

    /** Immutable heap probes, separated from width-dependent confirmation. */
    internal class Locations(
        private val className: (Long) -> String?,
        private val arrayLength: (Long) -> Long,
        private val debug: Boolean = false,
    ) {
        /** 已核实的数组：起点 → (种类, 数据区范围) */
        private val arrays = HashMap<Long, Pair<Kind, LongRange>>()
        private val rejected = HashSet<Long>()
        private val misses = HashSet<Pair<Long, Int>>()

        /**
         * width：这次访问的宽度。基本类型区靠“对 byte[] 做 2/4/8 字节宽的访问”确认(Java 代码写不出这种访问)，
         * 确认之后该数组的 1 字节访问也算字段；引用区是类型恰为 Object[] 的数组。
         */
        fun locate(offset: Long, width: Int = 0): Field? {
            // A later wide access can confirm a primitive array after an earlier
            // byte access failed. Confirmed ranges must therefore precede misses.
            for ((_, a) in arrays) if (offset in a.second) return Field(offset, a.first, "sf_" + offset.toString(16))
            val query = offset to width
            if (query in misses) return null
            // 往回找数组起点(静态字段数组可能很大)
            var s = offset and 7L.inv()
            val limit = maxOf(8L, offset - (4L shl 20))
            while (s >= limit) {
                if (s !in rejected) {
                    val name = className(s)
                    val kind = when (name) {
                        "[B", "byte[]" -> Kind.PRIMITIVE
                        "[Ljava.lang.Object;", "java.lang.Object[]" -> Kind.OBJECT
                        else -> null
                    }
                    // Hub names in this binary are immutable. A non-array address
                    // cannot become a static-field backing array in a later query.
                    if (kind == null) rejected.add(s)
                    if (debug && name != null && (name.startsWith("[") || name.endsWith("[]"))) io.vlinx.logging.Logger.INFO("static-fields probe 0x${offset.toString(16)} candidate 0x${s.toString(16)} $name")
                    if (kind != null) {
                        val length = try { arrayLength(s) } catch (t: Throwable) { -1L }
                        val size = if (kind == Kind.PRIMITIVE) length else length * 4
                        val data = (s + 8) until (s + 8 + size)
                        if (length >= 0 && offset in data) {
                            val confirmed = when (kind) { Kind.PRIMITIVE -> width > 1; Kind.OBJECT -> true }
                            if (confirmed) {
                                arrays[s] = kind to data
                                return Field(offset, kind, "sf_" + offset.toString(16))
                            }
                            misses.add(query)
                            return null   // 找到了所在数组但尚无法确认：不当作字段
                        }
                        // 这个数组覆盖不了本地址，但可能覆盖别的地址：不记为排除
                    }
                }
                s -= 8
            }
            misses.add(query)
            return null
        }

    }

    /** 镜像堆里有一个 StaticFieldsSupport 对象的字段指向这个数组 */
    private fun referencedByStaticFieldsSupport(array: Long): Boolean {
        val compressed = (array / 8).toInt()
        val size = binary.getHeapEndOffset()
        val chunk = 1 shl 20
        var at = binary.getHeapBaseOffset()
        while (at < size) {
            val len = minOf(chunk.toLong(), size - at).toInt()
            val data = try { binary.readHeapBytes(at, len) } catch (t: Throwable) { return false }
            var i = 0
            while (i + 4 <= len) {
                val v = (data[i].toInt() and 0xff) or ((data[i + 1].toInt() and 0xff) shl 8) or
                    ((data[i + 2].toInt() and 0xff) shl 16) or ((data[i + 3].toInt() and 0xff) shl 24)
                if (v == compressed) {
                    val field = at + i
                    // 引用所在对象：往回 64 字节内的对象起点
                    for (d in 0L..64L step 8) {
                        val start = (field - d) and 7L.inv()
                        if (start < 0) break
                        val cn = binary.heapObjectClassName(start)
                        if (debug && cn != null) io.vlinx.logging.Logger.INFO("static-fields referrer of 0x${array.toString(16)} at 0x${field.toString(16)}: object 0x${start.toString(16)} $cn")
                        if (cn == "com.oracle.svm.core.StaticFieldsSupport") return true
                    }
                }
                i += 4
            }
            at += len
        }
        return false
    }

    /** 镜像数组对象：(起点, 元素类型, 长度)，offset 落在它的数据区里 */
    data class PrimArray(val start: Long, val element: String, val length: Int)

    private val PRIM = mapOf("[I" to "int", "[J" to "long", "[B" to "byte", "[S" to "short", "[C" to "char", "[Z" to "boolean", "[D" to "double", "[F" to "float")
    private fun arrayElement(cls: String?): String? {
        if (cls == null) return null
        PRIM[cls]?.let { return it }
        if (!cls.startsWith("[")) return null
        // Object[] also backs SVM static fields. Its hub alone cannot distinguish
        // that storage from a user array; keep it unsupported until ownership is proven.
        if (cls == "[Ljava.lang.Object;") return null
        return ClassNameUtils.descriptorToType(cls).takeIf { it.endsWith("[]") }?.removeSuffix("[]")
    }
    private fun elemWidth(t: String) = when (t) { "long", "double" -> 8; "short", "char" -> 2; "byte", "boolean" -> 1; else -> 4 }

    fun arrayInfo(start: Long): PrimArray? {
        val element = arrayElement(binary.heapObjectClassName(start)) ?: return null
        val length = try { binary.readIntFromHeap(start + 4) } catch (t: Throwable) { return null }
        return if (length >= 0) PrimArray(start, element, length) else null
    }

    fun arrayAt(offset: Long): PrimArray? {
        var s = offset and 7L.inv()
        val limit = maxOf(8L, offset - (1L shl 16))
        while (s >= limit) {
            // Require an array hub and a data range containing this address.
            val elem = arrayElement(binary.heapObjectClassName(s))
            if (elem != null) {
                val len = try { binary.readIntFromHeap(s + 4) } catch (t: Throwable) { -1 }
                if (len >= 0 && offset >= s + 8 && offset < s + 8 + len.toLong() * elemWidth(elem)) return PrimArray(s, elem, len)
            }
            s -= 8
        }
        return null
    }

    /** value 字段指向数组 arr 的字符串对象(有多个时取第一个：内容都相同) */
    fun stringWithValue(arr: Long): Long? = synchronized(valueOwners) { valueOwners.getOrPut(arr) {
        val want = (arr / 8).toInt()
        val size = binary.getHeapEndOffset()
        var at = binary.getHeapBaseOffset()
        var found: Long? = null
        while (at < size && found == null) {
            val len = minOf((1L shl 20), size - at).toInt() and 3.inv()
            if (len <= 0) break
            val data = try { binary.readHeapBytes(at, len) } catch (t: Throwable) { break }
            var i = 0
            while (i + 4 <= len) {
                val v = (data[i].toInt() and 0xff) or ((data[i + 1].toInt() and 0xff) shl 8) or ((data[i + 2].toInt() and 0xff) shl 16) or ((data[i + 3].toInt() and 0xff) shl 24)
                if (v == want) {
                    val obj = at + i - 4
                    if (obj >= 0 && obj % 8 == 0L && (try { binary.getInstanceFromHeap(obj)?.value } catch (t: Throwable) { null }) is StringInstanceInfo) { found = obj; break }
                }
                i += 4
            }
            at += len
        }
        found
    } }
    private val valueOwners = HashMap<Long, Long?>()

    /** 引用区里指向 obj 的那个静态字段(唯一) */
    fun fieldHolding(obj: Long): Field? = synchronized(holders) { holders.getOrPut(obj) {
        val want = (obj / 8).toInt()
        val size = binary.getHeapEndOffset()
        val found = ArrayList<Field>()
        var at = binary.getHeapBaseOffset()
        while (at < size) {
            val len = minOf((1L shl 20), size - at).toInt() and 3.inv()
            if (len <= 0) break
            val data = try { binary.readHeapBytes(at, len) } catch (t: Throwable) { break }
            var i = 0
            while (i + 4 <= len) {
                val v = (data[i].toInt() and 0xff) or ((data[i + 1].toInt() and 0xff) shl 8) or ((data[i + 2].toInt() and 0xff) shl 16) or ((data[i + 3].toInt() and 0xff) shl 24)
                if (v == want) locate(at + i, 4)?.takeIf { it.kind == Kind.OBJECT }?.let(found::add)
                i += 4
            }
            at += len
        }
        found.singleOrNull()
    } }
    private val holders = HashMap<Long, Field?>()

    /** 初值：基本类型按宽度读出；引用只认 null 与字符串常量 */
    fun initializer(f: Field, width: Int, type: String): String? = try {
        when (f.kind) {
            Kind.PRIMITIVE -> {
                val bytes = binary.readHeapBytes(f.offset, width)
                var v = 0L
                for (i in 0 until width) v = v or ((bytes[i].toLong() and 0xff) shl (8 * i))
                when (type) {
                    "long" -> "${v}L"
                    "double" -> java.lang.Double.longBitsToDouble(v).let { if (it.isNaN() || it.isInfinite()) null else "$it" }
                    "float" -> java.lang.Float.intBitsToFloat(v.toInt()).let { if (it.isNaN() || it.isInfinite()) null else "${it}f" }
                    "boolean" -> if (v != 0L) "true" else "false"
                    "char" -> "(char) ${v.toInt() and 0xffff}"
                    "byte" -> "(byte) ${v.toByte()}"
                    "short" -> "(short) ${v.toShort()}"
                    else -> SsaBuilder.truncate(v, 4).toString()
                }
            }
            Kind.OBJECT -> {
                val target = (binary.readIntFromHeap(f.offset).toLong() and 0xffffffffL) * 8
                if (target == 0L) "null"
                else (binary.getInstanceFromHeap(target)?.value as? StringInstanceInfo)?.let { s -> quote(s.value) } ?: arrayLiteral(target)
            }
        }
    } catch (t: Throwable) { null }

    /** 引用字段初值的类型：null 返回 null(由用法决定) */
    fun initialType(f: Field): String? = try {
        if (f.kind != Kind.OBJECT) null else {
            val target = (binary.readIntFromHeap(f.offset).toLong() and 0xffffffffL) * 8
            if (target == 0L) null else if (binary.getInstanceFromHeap(target)?.value is StringInstanceInfo) "java.lang.String"
            else arrayElement(binary.heapObjectClassName(target))?.let { "$it[]" } ?: "?"
        }
    } catch (t: Throwable) { "?" }

    private val arrayLeaves = linkedSetOf<String>()
    private val boxedLayoutVerified = HashMap<String, Boolean>()

    private fun isVerifiedBoxedPrimitive(cls: String, expectedDesc: String, expectedSize: Int): Boolean =
        synchronized(boxedLayoutVerified) {
            boxedLayoutVerified.getOrPut(cls) {
                if (Hubs.of(binary).instanceSize(cls) != expectedSize) return@getOrPut false
                val home = PlatformJdk.homeFor(binary) ?: return@getOrPut false
                val bytes = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk(cls, home) ?: return@getOrPut false
                val fields = io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(bytes).fields
                    .filter { (it.access and 8) == 0 }
                fields.singleOrNull()?.descriptor == expectedDesc
            }
        }

    private fun boxedPrimitiveLiteral(target: Long): String? {
        val cls = binary.heapObjectClassName(target) ?: return null
        val (desc, size) = when (cls) {
            "java.lang.Boolean" -> "Z" to 8
            "java.lang.Byte" -> "B" to 8
            "java.lang.Short" -> "S" to 8
            "java.lang.Character" -> "C" to 8
            "java.lang.Integer" -> "I" to 8
            "java.lang.Float" -> "F" to 8
            "java.lang.Long" -> "J" to 16
            "java.lang.Double" -> "D" to 16
            else -> return null
        }
        if (!isVerifiedBoxedPrimitive(cls, desc, size)) return null
        return when (cls) {
            "java.lang.Boolean" -> when (binary.readHeapByte(target, 4L)) {
                0 -> "java.lang.Boolean.FALSE"
                1 -> "java.lang.Boolean.TRUE"
                else -> null
            }
            "java.lang.Byte" -> binary.readHeapByte(target, 4L)?.let { "java.lang.Byte.valueOf((byte) ${it.toByte()})" }
            "java.lang.Short" -> binary.readHeapByte(target, 4L)?.let { lo ->
                binary.readHeapByte(target, 5L)?.let { hi ->
                    "java.lang.Short.valueOf((short) ${((hi shl 8) or lo).toShort()})"
                }
            }
            "java.lang.Character" -> binary.readHeapByte(target, 4L)?.let { lo ->
                binary.readHeapByte(target, 5L)?.let { hi ->
                    "java.lang.Character.valueOf((char) ${((hi shl 8) or lo) and 0xffff})"
                }
            }
            "java.lang.Integer" -> binary.readHeapWord(target, 4L)?.let { "java.lang.Integer.valueOf($it)" }
            "java.lang.Float" -> binary.readHeapWord(target, 4L)?.let { bits ->
                val f = java.lang.Float.intBitsToFloat(bits)
                when {
                    f.isNaN() -> "java.lang.Float.valueOf(java.lang.Float.NaN)"
                    f == java.lang.Float.POSITIVE_INFINITY -> "java.lang.Float.valueOf(java.lang.Float.POSITIVE_INFINITY)"
                    f == java.lang.Float.NEGATIVE_INFINITY -> "java.lang.Float.valueOf(java.lang.Float.NEGATIVE_INFINITY)"
                    else -> "java.lang.Float.valueOf(${f}f)"
                }
            }
            "java.lang.Long" -> try {
                "java.lang.Long.valueOf(${binary.readLongFromHeap(target + 8L)}L)"
            } catch (_: Throwable) { null }
            "java.lang.Double" -> try {
                val d = binary.readDoubleFromHeap(target + 8L)
                when {
                    d.isNaN() -> "java.lang.Double.valueOf(java.lang.Double.NaN)"
                    d == java.lang.Double.POSITIVE_INFINITY -> "java.lang.Double.valueOf(java.lang.Double.POSITIVE_INFINITY)"
                    d == java.lang.Double.NEGATIVE_INFINITY -> "java.lang.Double.valueOf(java.lang.Double.NEGATIVE_INFINITY)"
                    else -> "java.lang.Double.valueOf($d)"
                }
            } catch (_: Throwable) { null }
            else -> null
        }
    }

    private val heapArrays = HeapArrayGraph(::readArray)

    fun arrayDependencies(): Set<String> = heapArrays.elementTypes().map { it.substringBefore('[') }
        .filterTo(linkedSetOf()) { it !in PRIM.values } + arrayLeaves

    /** Canonical references share one allocation even through different static fields. */
    fun arrayLiteral(obj: Long): String? {
        heapArrays.include(obj) ?: return null
        val home = mainOwner(binary) ?: return null
        declarations.getOrPut(home) { java.util.concurrent.ConcurrentHashMap() }["nia\$ArrayHeap"] = heapArrays.declaration()
        return "$home.nia\$ArrayHeap.${heapArrays.name(obj)}"
    }

    private fun readArray(obj: Long): HeapArrayGraph.Node? {
        val info = arrayInfo(obj) ?: return null
        val elem = info.element
        val len = info.length
        if (len > 4096) return null
        val w = elemWidth(elem)
        val bytes = binary.readHeapBytes(obj + 8, len * w)
        val items = (0 until len).map { i ->
            var v = 0L
            for (b in 0 until w) v = v or ((bytes[i * w + b].toLong() and 0xff) shl (8 * b))
            val text = when (elem) {
                "long" -> "${v}L"; "boolean" -> if (v != 0L) "true" else "false"; "char" -> "(char) ${v and 0xffff}"
                "byte" -> "(byte) ${v.toByte()}"; "short" -> "(short) ${v.toShort()}"
                "double" -> java.lang.Double.longBitsToDouble(v).takeIf { it.isFinite() }?.toString() ?: return null
                "float" -> java.lang.Float.intBitsToFloat(v.toInt()).takeIf { it.isFinite() }?.let { "${it}f" } ?: return null
                "int" -> v.toInt().toString()
                else -> {
                    val target = v * 8
                    if (target == 0L) "null"
                    else if (arrayElement(binary.heapObjectClassName(target)) != null)
                        return@map HeapArrayGraph.Item.Reference(target)
                    else (binary.getInstanceFromHeap(target)?.value as? StringInstanceInfo)?.let { quote(it.value) }
                        ?: Enums.of(binary).constantAt(target)?.let { (type, c) -> arrayLeaves.add(type); "$type.${c.name}" }
                        ?: boxedPrimitiveLiteral(target)
                        ?: return null
                }
            }
            HeapArrayGraph.Item.Literal(text)
        }
        return HeapArrayGraph.Node(elem, items)
    }

    private fun quote(s: String) = buildString {
        append('"')
        for (c in s) when {
            c == '"' -> append("\\\"")
            c == '\\' -> append("\\\\")
            c == '\n' -> append("\\n")
            c == '\r' -> append("\\r")
            c == '\t' -> append("\\t")
            c.code < 0x20 || c.code > 0x7e -> append("\\u%04x".format(c.code))
            else -> append(c)
        }
        append('"')
    }

    companion object {
        private val cache = java.util.WeakHashMap<BinaryFile, StaticFields>()
        private val mainOwnerCache = java.util.WeakHashMap<BinaryFile, String?>()
        fun of(binary: BinaryFile): StaticFields = synchronized(cache) { cache.getOrPut(binary) { StaticFields(binary) } }

        /**
         * Resolves the real user main class that hosts shared recovered static fields/arrays.
         * When user `main` was inlined into `JavaMainWrapper.runCore0`, resolves the actual
         * user entry class from `runCore0`'s inline contexts via `NativeInlineMain.owner`.
         */
        fun mainOwner(binary: BinaryFile): String? = synchronized(mainOwnerCache) {
            if (mainOwnerCache.containsKey(binary)) return@synchronized mainOwnerCache[binary]
            val mapping = binary.svmMapping()
            val mainAddr = binary.getJavaMainAddr()
            val info = mapping.getMethodInfo(mainAddr)
            val resolved = when {
                info == null -> null
                info.qualifiedName != "com.oracle.svm.core.JavaMainWrapper.runCore0" -> info.className
                else -> {
                    val stacks = mapping.getAllInlineContextsForRange(mainAddr, mapping.getNextMethodAddr(mainAddr)).values
                    io.vlinx.image.analyzer.ir1.analysis.NativeInlineMain.owner(stacks) ?: info.className
                }
            }
            mainOwnerCache[binary] = resolved
            resolved
        }

        /** 类名 → 要声明的静态字段(名字 → 声明文本)。由 ClassCodeGenerator 输出 */
        val declarations = java.util.concurrent.ConcurrentHashMap<String, MutableMap<String, String>>()
    }
}
