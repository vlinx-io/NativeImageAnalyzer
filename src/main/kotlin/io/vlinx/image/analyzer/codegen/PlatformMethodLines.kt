package io.vlinx.image.analyzer.codegen

import java.io.ByteArrayInputStream
import java.io.DataInputStream

/** Match native source-line metadata against a bootstrap class's actual method table.
 * No application classes are loaded. Missing or ambiguous line information is unknown.
 */
internal object PlatformMethodLines {
    data class Shape(val name: String, val descriptor: String, val isStatic: Boolean, val lines: Set<Int>, val isPublic: Boolean = true,
                     /** 方法体只是把全部形参(再加若干常量)原样转交给另一个方法："名字:描述符"，
                      *  转交后再装箱的在末尾加 ":box" */
                     val delegatesTo: String? = null, val isAbstract: Boolean = false, val isBridge: Boolean = false) {
        val parameterCount: Int get() {
            var at = 1; var count = 0
            while (descriptor[at] != ')') {
                while (descriptor[at] == '[') at++
                at = if (descriptor[at] == 'L') descriptor.indexOf(';', at) + 1 else at + 1
                count++
            }
            return count
        }
    }

    fun select(methods: List<Shape>, name: String, nativeLines: Set<Int>): Shape? {
        if (nativeLines.size < 2 || nativeLines.any { it <= 0 }) return null
        return methods.filter { it.name == name && it.lines.containsAll(nativeLines) }.singleOrNull()
    }

    private val cache = HashMap<String, List<Shape>>()
    fun methods(owner: String): List<Shape> = cache.getOrPut(owner) {
        try {
            val klass = Class.forName(owner, false, null)
            val resource = "/" + klass.name.replace('.', '/') + ".class"
            klass.getResourceAsStream(resource)?.use { read(it.readBytes()) }.orEmpty()
        } catch (_: Exception) { emptyList() }
          catch (_: LinkageError) { emptyList() }
    }

    /** 从指定 JDK 的 jrt 镜像读取类的方法表(类文件与构建镜像的 JDK 版本一致时，行号才可信) */
    private val jdkCache = HashMap<Pair<String, String>, List<Shape>?>()
    private val jrtCache = HashMap<String, java.nio.file.FileSystem?>()
    private val jrtModulesCache = HashMap<String, List<java.nio.file.Path>>()
    private val jdkClassPathCache = HashMap<Pair<String, String>, java.nio.file.Path?>()

    private val jrtPackagesCache = HashMap<String, Map<String, List<java.nio.file.Path>>>()

    private fun resolveJdkClassPath(owner: String, javaHome: String): java.nio.file.Path? = synchronized(jdkCache) {
        val key = owner to javaHome
        if (key in jdkClassPathCache) return jdkClassPathCache[key]
        val pkg = owner.substringBeforeLast('.', "")
        val byPkg = jrtPackagesCache.getOrPut(javaHome) {
            val fs = jrtCache.getOrPut(javaHome) {
                try { java.nio.file.FileSystems.newFileSystem(java.net.URI.create("jrt:/"), mapOf("java.home" to javaHome)) } catch (_: Exception) { null }
            } ?: return@getOrPut emptyMap()
            val pkgsRoot = fs.getPath("/packages")
            if (!java.nio.file.Files.isDirectory(pkgsRoot)) return@getOrPut emptyMap()
            val map = HashMap<String, MutableList<java.nio.file.Path>>()
            val modulesRoot = fs.getPath("/modules")
            java.nio.file.Files.list(pkgsRoot).use { pkgDirs ->
                pkgDirs.forEach { pkgDir ->
                    val pkgName = pkgDir.fileName.toString()
                    java.nio.file.Files.list(pkgDir).use { modLinks ->
                        modLinks.forEach { modLink ->
                            val modName = modLink.fileName.toString()
                            map.getOrPut(pkgName) { ArrayList() }.add(modulesRoot.resolve(modName))
                        }
                    }
                }
            }
            map
        }
        val candidateMods = if (byPkg.isNotEmpty()) {
            byPkg[pkg].orEmpty()
        } else {
            jrtModulesCache.getOrPut(javaHome) {
                val fs = jrtCache.getOrPut(javaHome) {
                    try { java.nio.file.FileSystems.newFileSystem(java.net.URI.create("jrt:/"), mapOf("java.home" to javaHome)) } catch (_: Exception) { null }
                } ?: return@getOrPut emptyList()
                val modules = fs.getPath("/modules")
                java.nio.file.Files.list(modules).use { stream -> stream.toList() }
            }
        }
        if (candidateMods.isEmpty()) {
            jdkClassPathCache[key] = null
            return null
        }
        val relative = owner.replace('.', '/') + ".class"
        var found: java.nio.file.Path? = null
        for (mod in candidateMods) {
            val candidate = mod.resolve(relative)
            if (java.nio.file.Files.exists(candidate)) {
                found = candidate
                break
            }
        }
        jdkClassPathCache[key] = found
        found
    }

    /** Fast cached existence check in the selected platform JDK without parsing classfile bytecode. */
    fun hasClassInJdk(owner: String, javaHome: String): Boolean = resolveJdkClassPath(owner, javaHome) != null

    fun methodsFromJdk(owner: String, javaHome: String): List<Shape>? = synchronized(jdkCache) {
        val key = owner to javaHome
        if (key in jdkCache) return jdkCache[key]
        val bytes = classBytesFromJdk(owner, javaHome)
        val shapes = bytes?.let { read(it) }
        jdkCache[key] = shapes
        shapes
    }

    /** Shared with bytecode proofs so native line numbers and instructions
     * always come from the same explicitly selected platform image. */
    fun classBytesFromJdk(owner: String, javaHome: String): ByteArray? = synchronized(jdkCache) {
        val found = resolveJdkClassPath(owner, javaHome) ?: return null
        java.nio.file.Files.readAllBytes(found)
    }

    fun shapes(bytes: ByteArray): List<Shape> = read(bytes)

    private fun read(bytes: ByteArray): List<Shape> {
        val input = DataInputStream(ByteArrayInputStream(bytes))
        require(input.readInt() == 0xcafebabe.toInt())
        input.readUnsignedShort(); input.readUnsignedShort()
        val utf = arrayOfNulls<String>(input.readUnsignedShort())
        val refA = IntArray(utf.size); val refB = IntArray(utf.size)
        var index = 1
        while (index < utf.size) {
            when (input.readUnsignedByte()) {
                1 -> utf[index] = input.readUTF()
                10, 11, 12 -> { refA[index] = input.readUnsignedShort(); refB[index] = input.readUnsignedShort() }
                7 -> refA[index] = input.readUnsignedShort()
                3, 4, 9, 17, 18 -> input.skipNBytes(4)
                5, 6 -> { input.skipNBytes(8); index++ }
                8, 16, 19, 20 -> input.skipNBytes(2)
                15 -> input.skipNBytes(3)
                else -> error("Unknown constant-pool entry")
            }
            index++
        }
        input.skipNBytes(6)
        input.skipNBytes(input.readUnsignedShort() * 2L)
        fun attributes(stream: DataInputStream, consume: (String, ByteArray) -> Unit) {
            repeat(stream.readUnsignedShort()) {
                val name = utf[stream.readUnsignedShort()].orEmpty()
                val length = stream.readInt(); require(length in 0..bytes.size)
                val data = stream.readNBytes(length); require(data.size == length)
                consume(name, data)
            }
        }
        repeat(input.readUnsignedShort()) {
            input.skipNBytes(6); attributes(input) { _, _ -> }
        }
        val methods = ArrayList<Shape>()
        repeat(input.readUnsignedShort()) {
            val access = input.readUnsignedShort()
            val name = utf[input.readUnsignedShort()] ?: error("Missing method name")
            val descriptor = utf[input.readUnsignedShort()] ?: error("Missing descriptor")
            val lines = linkedSetOf<Int>()
            var delegatesTo: String? = null
            attributes(input) { attribute, data ->
                if (attribute == "Code") {
                    val code = DataInputStream(ByteArrayInputStream(data))
                    code.skipNBytes(4)
                    val size = code.readInt(); require(size in 0..data.size)
                    val body = code.readNBytes(size)
                    delegatesTo = delegation(body, descriptor, access and 8 != 0) { cp ->
                        val nat = refB[cp]; if (nat == 0) return@delegation null
                        val owner = utf[refA[refA[cp]]]?.replace('/', '.') ?: return@delegation null
                        "$owner.${utf[refA[nat]] ?: return@delegation null}" to (utf[refB[nat]] ?: return@delegation null)
                    }
                    code.skipNBytes(code.readUnsignedShort() * 8L)
                    attributes(code) { nested, table ->
                        if (nested == "LineNumberTable") {
                            val entries = DataInputStream(ByteArrayInputStream(table))
                            repeat(entries.readUnsignedShort()) { entries.readUnsignedShort(); lines.add(entries.readUnsignedShort()) }
                        }
                    }
                }
            }
            methods.add(Shape(name, descriptor, access and 8 != 0, lines, access and 1 != 0, delegatesTo, access and 0x400 != 0, (access and 0x1040) != 0))
        }
        return methods
    }

    /**
     * 字节码形态：依次装载全部形参(按槽位)、若干常量、一条调用、返回。
     * 满足时返回被调用方法的 (名字, 描述符)。
     */
    private fun delegation(code: ByteArray, descriptor: String, isStatic: Boolean, method: (Int) -> Pair<String, String>?): String? {
        val sizes = ArrayList<Int>(); var at = 1
        if (!isStatic) sizes.add(1)
        while (descriptor[at] != ')') {
            val c = descriptor[at]
            while (descriptor[at] == '[') at++
            at = if (descriptor[at] == 'L') descriptor.indexOf(';', at) + 1 else at + 1
            sizes.add(if (c == 'J' || c == 'D') 2 else 1)
        }
        var pc = 0; var slot = 0
        fun u1() = code[pc++].toInt() and 0xff
        // 形态三：new C; dup; …; invokespecial C.<init>; areturn
        var created = false
        if (code.size > 4 && (code[0].toInt() and 0xff) == 0xbb && (code[3].toInt() and 0xff) == 0x59) { pc = 4; created = true }
        var contiguous = true
        for (size in sizes) {
            if (pc >= code.size) { contiguous = false; break }
            val op = u1()
            val loaded = when (op) {
                in 0x15..0x19 -> if (pc < code.size) u1() else { contiguous = false; -1 } // iload..aload n
                in 0x1a..0x2d -> (op - 0x1a) % 4                                         // xload_0..3
                else -> { contiguous = false; -1 }
            }
            if (!contiguous || loaded != slot) { contiguous = false; break }
            slot += size
        }
        if (contiguous) {
            fun descParamCount(desc: String): Int {
                if (!desc.startsWith("(")) return -1
                var i = 1; var n = 0
                while (i < desc.length && desc[i] != ')') {
                    while (i < desc.length && desc[i] == '[') i++
                    if (i >= desc.length) return -1
                    if (desc[i] == 'L') {
                        val semi = desc.indexOf(';', i)
                        if (semi < 0) return -1
                        i = semi + 1
                    } else {
                        i++
                    }
                    n++
                }
                return if (i < desc.length && desc[i] == ')') n else -1
            }
            val preserved = sizes.size
            var depth = preserved
            var derived = false
            while (pc < code.size) {
                when (val op = u1()) {
                    in 0x01..0x0f -> depth++                             // aconst_null, iconst, lconst, fconst, dconst
                    0x10, 0x12 -> { pc += 1; depth++ }                   // bipush, ldc
                    0x11, 0x13, 0x14 -> { pc += 2; depth++ }             // sipush, ldc_w, ldc2_w
                    in 0x15..0x19 -> { pc += 1; derived = true; depth++ } // 再次装载形参：用来计算附加实参
                    in 0x1a..0x2d -> { derived = true; depth++ }
                    0xb6, 0xb7, 0xb8 -> {                        // invokevirtual/special/static
                        val cp = (u1() shl 8) or u1()
                        val target = method(cp) ?: return null
                        if (pc >= code.size) return null
                        val pCount = descParamCount(target.second)
                        if (pCount < 0) return null
                        val argCount = pCount + (if (op == 0xb8) 0 else 1)
                        // 后面紧跟的不是返回/丢弃/装箱：这是计算附加实参的调用，继续往下找最终转交
                        val nextOp = code[pc].toInt() and 0xff
                        val isIntermediate = (nextOp !in 0xac..0xb1 && nextOp != 0x57 && nextOp != 0xb8 && nextOp != 0xb6) ||
                            (nextOp == 0xb6 || nextOp == 0xb8 && !(pc + 3 < code.size && (code[pc + 3].toInt() and 0xff) in 0xac..0xb1))
                        if (isIntermediate) {
                            // Intermediate call may only compute extra arguments above the preserved formal parameters;
                            // if it consumes `this` or any formal parameter (e.g. `getMergedBeanDefinition().getResolvableType()`),
                            // the outer method is a call chain, not a parameter-preserving delegation.
                            if (depth - argCount < preserved || target.second.endsWith(")V")) return null
                            depth = depth - argCount + 1
                            derived = true
                            continue
                        }
                        val expectedDepth = if (created) argCount - 1 else argCount
                        if (depth != expectedDepth) return null
                        var suffix = if (created) ":new" else ""
                        if (created && !target.first.endsWith(".<init>")) return null
                        // 形态一的变体：转交后装箱 X.valueOf(基本类型)
                        if (!created && (code[pc].toInt() and 0xff) == 0xb8 && pc + 3 < code.size) {
                            val boxing = method(((code[pc + 1].toInt() and 0xff) shl 8) or (code[pc + 2].toInt() and 0xff))
                            if (boxing != null && boxing.first.endsWith(".valueOf") && boxing.second.matches(Regex("\\([IJCZBSFD]\\)L.*;"))) { pc += 3; suffix = ":box" }
                        }
                        // 形态二：转交后丢弃结果、返回 this (pop; aload_0; areturn)
                        if (!created && !isStatic && pc + 3 == code.size && (code[pc].toInt() and 0xff) == 0x57 &&
                            (code[pc + 1].toInt() and 0xff) == 0x2a && (code[pc + 2].toInt() and 0xff) == 0xb0) return "${target.first}:${target.second}:this"
                        val ret = u1()
                        if (derived && suffix.isEmpty()) suffix = ":derived"
                        return if (ret in 0xac..0xb1 && pc == code.size) "${target.first}:${target.second}$suffix" else null
                    }
                    else -> return null
                }
            }
            return null
        }
        return interleavedDelegation(code, sizes, isStatic, method)
    }

    /**
     * Interleaved-constant delegation: formal parameters `0..sizes.size-1` loaded in order with
     * interleaved `aconst_null` / `iconst_*` / `bipush` / `sipush`, followed by a single
     * `invokevirtual`/`invokespecial`/`invokestatic` and `return` (or `pop; aload_0; areturn`).
     */
    private fun interleavedDelegation(code: ByteArray, sizes: List<Int>, isStatic: Boolean,
                                      method: (Int) -> Pair<String, String>?): String? {
        var pc = 0; var paramIdx = 0; var expectedSlot = 0
        var sawInterleavedConst = false
        val slots = ArrayList<String>()
        fun u1() = code[pc++].toInt() and 0xff
        fun descriptorArgKinds(desc: String, hasReceiver: Boolean): List<Char>? {
            if (!desc.startsWith("(")) return null
            val out = ArrayList<Char>()
            if (hasReceiver) out.add('L')
            var i = 1
            while (i < desc.length && desc[i] != ')') {
                val c = desc[i]
                out.add(if (c == '[' || c == 'L') 'L' else c)
                while (i < desc.length && desc[i] == '[') i++
                if (i >= desc.length) return null
                i = if (desc[i] == 'L') {
                    val semi = desc.indexOf(';', i)
                    if (semi < 0) return null
                    semi + 1
                } else i + 1
            }
            return if (i < desc.length && desc[i] == ')') out else null
        }
        while (pc < code.size) {
            when (val op = u1()) {
                0x01 -> {                                   // aconst_null
                    if (paramIdx < sizes.size) sawInterleavedConst = true
                    slots.add("cnull")
                }
                in 0x02..0x08 -> {                          // iconst_m1..iconst_5
                    if (paramIdx < sizes.size) sawInterleavedConst = true
                    slots.add("c${(op - 0x03).toLong()}")
                }
                0x10 -> {                                   // bipush
                    if (pc >= code.size) return null
                    if (paramIdx < sizes.size) sawInterleavedConst = true
                    slots.add("c${code[pc++].toLong()}")
                }
                0x11 -> {                                   // sipush
                    if (pc + 1 >= code.size) return null
                    if (paramIdx < sizes.size) sawInterleavedConst = true
                    val hi = code[pc++].toInt()
                    val lo = code[pc++].toInt() and 0xff
                    slots.add("c${((hi shl 8) or lo).toLong()}")
                }
                in 0x15..0x19, in 0x1a..0x2d -> {
                    val loaded = if (op in 0x15..0x19) {
                        if (pc >= code.size) return null
                        u1()
                    } else (op - 0x1a) % 4
                    if (paramIdx >= sizes.size || loaded != expectedSlot) return null
                    slots.add("p$paramIdx")
                    expectedSlot += sizes[paramIdx]
                    paramIdx++
                }
                0xb6, 0xb7, 0xb8 -> {                       // invokevirtual/special/static
                    if (paramIdx != sizes.size || !sawInterleavedConst || pc + 1 >= code.size) return null
                    val cp = (u1() shl 8) or u1()
                    val target = method(cp) ?: return null
                    val argKinds = descriptorArgKinds(target.second, op != 0xb8) ?: return null
                    if (argKinds.size != slots.size) return null
                    for (i in slots.indices) {
                        val s = slots[i]
                        val k = argKinds[i]
                        if (s == "cnull" && k != 'L') return null
                        if (s.startsWith("c") && s != "cnull" && k !in setOf('I', 'B', 'S', 'C', 'Z')) return null
                    }
                    if (pc >= code.size) return null
                    val mapSuffix = ":map=${slots.joinToString(",")}"
                    if (!isStatic && pc + 3 == code.size && (code[pc].toInt() and 0xff) == 0x57 &&
                        (code[pc + 1].toInt() and 0xff) == 0x2a && (code[pc + 2].toInt() and 0xff) == 0xb0) {
                        return "${target.first}:${target.second}:this$mapSuffix"
                    }
                    val ret = u1()
                    return if (ret in 0xac..0xb1 && pc == code.size) "${target.first}:${target.second}$mapSuffix" else null
                }
                else -> return null
            }
        }
        return null
    }
}
