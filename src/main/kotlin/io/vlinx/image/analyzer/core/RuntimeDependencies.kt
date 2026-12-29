package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardOpenOption.CREATE_NEW
import java.security.MessageDigest
import java.util.jar.JarFile
import java.util.zip.ZipFile

/** Explicit JVM runtime dependencies. They supply implementations and linkage
 * contracts, never replacement business bodies. Native targets must independently
 * match a linkage contract before using it. The output records their
 * exact hashes and omits their source skeletons so javac cannot shadow them. */
internal object RuntimeDependencies {
    data class Artifact(val path: String, val sha256: String, val classes: Int)
    class Index private constructor(val artifacts: List<Artifact>, private val owners: Map<String, Path>) {
        private val classCache = HashMap<String, PlatformBytecode.ClassInfo>()
        private val shapeCache = HashMap<String, List<PlatformMethodLines.Shape>>()
        private val artifactHashByPath: Map<Path, String> = artifacts.associate { Path.of(it.path) to it.sha256 }
        private val loadedJars = HashMap<Path, Map<String, ByteArray>>()
        fun contains(owner: String): Boolean = owner in owners
        fun verify() = artifacts.forEach { require(digest(Path.of(it.path)) == it.sha256) { "Runtime dependency changed: ${it.path}" } }

        /** Parse bytes only; never load or initialize dependency classes. */
        fun methods(owner: String): List<PlatformBytecode.Method>? = classInfo(owner)?.methods

        fun shapes(owner: String): List<PlatformMethodLines.Shape>? = synchronized(shapeCache) {
            shapeCache[owner]?.let { return@synchronized it }
            classBytes(owner)?.let { PlatformMethodLines.shapes(it).also { s -> shapeCache[owner] = s } }
        }

        fun fields(owner: String): List<PlatformBytecode.Field>? = classInfo(owner)?.fields

        fun classSignature(owner: String): String? = classInfo(owner)?.signature

        fun superClass(owner: String): String? = classInfo(owner)?.superName

        fun interfaces(owner: String): List<String> = classInfo(owner)?.interfaces.orEmpty()

        fun isPublicClass(owner: String): Boolean = (classInfo(owner)?.access?.and(0x0001) ?: 0) != 0

        fun classesInPackage(pkg: String): List<String> = owners.keys.filter { it.substringBeforeLast('.', "") == pkg }

        fun sourceTypeName(binaryName: String, depth: Int = 0): String {
            if (depth >= 16) return binaryName
            val info = classInfo(binaryName) ?: return binaryName
            val entry = info.innerClasses.firstOrNull { it.inner == binaryName } ?: return binaryName
            val outer = entry.outer ?: return binaryName
            val simple = entry.simpleName ?: return binaryName
            if (outer !in owners) return binaryName
            return "${sourceTypeName(outer, depth + 1)}.$simple"
        }

        fun isSourceAccessible(callerOwner: String, targetBinaryName: String): Boolean {
            val samePackage = callerOwner.substringBeforeLast('.', "") == targetBinaryName.substringBeforeLast('.', "")
            var cur: String? = targetBinaryName
            var hops = 0
            while (cur != null && hops++ < 16) {
                val info = classInfo(cur) ?: return false
                val ic = info.innerClasses.firstOrNull { it.inner == cur }
                if (ic != null) {
                    if (ic.outer == null || ic.simpleName == null) return false
                    if (!samePackage && (ic.access and 0x0001) == 0) return false
                    if (samePackage && (ic.access and 0x0002) != 0) return false
                    cur = ic.outer
                } else {
                    if (!samePackage && (info.access and 0x0001) == 0) return false
                    if (samePackage && (info.access and 0x0002) != 0) return false
                    return true
                }
            }
            return false
        }

        fun isNewAccessible(callerOwner: String, owner: String, descriptor: String): Boolean {
            if (!isSourceAccessible(callerOwner, owner)) return false
            val prefix = descriptor.substringBefore(')')
            val m = methods(owner)?.firstOrNull { it.name == "<init>" && it.descriptor.substringBefore(')') == prefix } ?: return false
            if ((m.access and 0x0002) != 0) return false
            if ((m.access and 0x0001) != 0) return true
            return callerOwner.substringBeforeLast('.', "") == owner.substringBeforeLast('.', "")
        }

        fun isMethodAccessible(callerOwner: String, owner: String, name: String, descriptor: String,
                               hubs: Hubs, superInitReceiver: Boolean = false, selfReceiver: Boolean = false): Boolean {
            if (!isSourceAccessible(callerOwner, owner)) return false
            val m = methods(owner)?.firstOrNull { it.name == name && it.descriptor == descriptor } ?: return false
            if ((m.access and 0x0002) != 0) return false
            if ((m.access and 0x0001) != 0) return true
            val samePackage = callerOwner.substringBeforeLast('.', "") == owner.substringBeforeLast('.', "")
            if (samePackage) return true
            if ((m.access and 0x0004) == 0) return false
            if (name == "<init>") return superInitReceiver && hubs.hub(callerOwner)?.superName == owner
            if ((m.access and 0x0008) != 0) return owner in hubs.superChain(callerOwner)
            return selfReceiver && owner in hubs.superChain(callerOwner)
        }

        private fun classBytes(owner: String): ByteArray? {
            val path = owners[owner] ?: return null
            val jarEntries = synchronized(loadedJars) {
                loadedJars[path] ?: run {
                    val expected = artifactHashByPath[path] ?: error("Unknown runtime dependency: $path")
                    require(digest(path) == expected) { "Runtime dependency changed: $path" }
                    val map = HashMap<String, ByteArray>()
                    JarFile(path.toFile(), false, ZipFile.OPEN_READ, Runtime.version()).use { jar ->
                        jar.versionedStream().use { entries ->
                            entries.forEach { entry ->
                                if (!entry.isDirectory && entry.name.endsWith(".class") &&
                                    !entry.name.startsWith("META-INF/") && entry.name != "module-info.class"
                                ) {
                                    val className = entry.name.removeSuffix(".class").replace('/', '.')
                                    jar.getInputStream(entry).use { map[className] = it.readBytes() }
                                }
                            }
                        }
                    }
                    require(digest(path) == expected) { "Runtime dependency changed while reading: $path" }
                    loadedJars[path] = map
                    map
                }
            }
            return jarEntries[owner] ?: error("Missing runtime class $owner")
        }

        private fun classInfo(owner: String): PlatformBytecode.ClassInfo? = synchronized(classCache) {
            classCache[owner]?.let { return@synchronized it }
            classBytes(owner)?.let { PlatformBytecode.readClass(it).also { c -> classCache[owner] = c } }
        }

        companion object {
            fun read(paths: List<Path>): Index {
                require(paths.isNotEmpty()) { "Runtime classpath is empty" }
                val owners = linkedMapOf<String, Path>()
                val artifacts = paths.map { it.toRealPath() }.distinct().map { path ->
                    require(Files.isRegularFile(path)) { "Runtime dependencies must be JAR files: $path" }
                    val before = digest(path)
                    val classes = JarFile(path.toFile(), false, ZipFile.OPEN_READ, Runtime.version()).use { jar ->
                        jar.versionedStream().use { entries ->
                            entries.filter { !it.isDirectory && it.name.endsWith(".class") &&
                                !it.name.startsWith("META-INF/") && it.name != "module-info.class" }
                                .map { it.name.removeSuffix(".class").replace('/', '.') }.toList()
                        }
                    }
                    // Resource-only/marker JARs are legitimate classpath
                    // entries. Retain their integrity record without owners.
                    for (owner in classes) require(owners.putIfAbsent(owner, path) == null) { "Duplicate runtime class $owner in $path" }
                    require(digest(path) == before) { "Runtime dependency changed while reading: $path" }
                    Artifact(path.toString(), before, classes.size)
                }
                return Index(artifacts, owners)
            }
        }
    }

    data class Binding(val target: Long, val owner: String, val name: String, val descriptor: String,
                       val kind: String, val nativeLines: List<Int>, val nativeSymbol: String?)
    private data class State(val index: Index, val initializationUsers: MutableSet<String> = linkedSetOf(),
                             val classUsers: MutableSet<String> = linkedSetOf(),
                             val bindings: MutableSet<Binding> = linkedSetOf())
    private val states = java.util.WeakHashMap<BinaryFile, State>()
    fun install(binary: BinaryFile, paths: List<Path>) {
        val index = Index.read(paths)
        synchronized(states) {
            check(binary !in states) { "Runtime dependencies already configured" }
            states[binary] = State(index)
        }
    }
    fun contains(binary: BinaryFile, owner: String): Boolean = synchronized(states) { states[binary]?.index?.contains(owner) == true }
    fun sourceTypeName(binary: BinaryFile, owner: String): String = synchronized(states) {
        states[binary]?.index?.sourceTypeName(owner) ?: owner
    }
    fun isSourceAccessible(binary: BinaryFile, callerOwner: String, target: String): Boolean = synchronized(states) {
        states[binary]?.index?.isSourceAccessible(callerOwner, target) == true
    }
    fun isNewAccessible(binary: BinaryFile, callerOwner: String, owner: String, descriptor: String): Boolean = synchronized(states) {
        states[binary]?.index?.isNewAccessible(callerOwner, owner, descriptor) == true
    }
    fun isMethodAccessible(binary: BinaryFile, callerOwner: String, owner: String, name: String, descriptor: String,
                           superInitReceiver: Boolean = false, selfReceiver: Boolean = false): Boolean {
        val hubs = Hubs.of(binary)
        return synchronized(states) {
            states[binary]?.index?.isMethodAccessible(callerOwner, owner, name, descriptor, hubs, superInitReceiver, selfReceiver) == true
        }
    }
    fun methods(binary: BinaryFile, owner: String): List<PlatformBytecode.Method>? = synchronized(states) {
        states[binary]?.index?.methods(owner)
    }
    fun shapes(binary: BinaryFile, owner: String): List<PlatformMethodLines.Shape>? = synchronized(states) {
        states[binary]?.index?.shapes(owner)
    }
    fun fields(binary: BinaryFile, owner: String): List<PlatformBytecode.Field>? = synchronized(states) {
        states[binary]?.index?.fields(owner)
    }
    fun isPublicClass(binary: BinaryFile, owner: String): Boolean = synchronized(states) {
        states[binary]?.index?.isPublicClass(owner) == true
    }
    fun classesInPackage(binary: BinaryFile, pkg: String): List<String> = synchronized(states) {
        states[binary]?.index?.classesInPackage(pkg).orEmpty()
    }
    fun classSignature(binary: BinaryFile, owner: String): String? = synchronized(states) {
        states[binary]?.index?.classSignature(owner)
    }

    fun superClass(binary: BinaryFile, owner: String): String? = synchronized(states) {
        states[binary]?.index?.superClass(owner)
    }
    fun interfaces(binary: BinaryFile, owner: String): List<String> = synchronized(states) {
        states[binary]?.index?.interfaces(owner).orEmpty()
    }
    fun recordBinding(binary: BinaryFile, target: Long, signature: CoreSignature, lines: Set<Int>, kind: String) {
        synchronized(states) {
            val state = states[binary] ?: return
            check(state.index.contains(signature.owner))
            state.bindings.add(Binding(target, signature.owner, signature.name, signature.descriptor, kind, lines.sorted(),
                binary.svmMapping().getMethodInfo(target)?.methodName))
        }
    }

    private fun registerHelperUser(binary: BinaryFile, caller: String, helperName: String,
                                   targetSet: (State) -> MutableSet<String>) {
        if (binary.svmMapping().methodsOf(caller, helperName).isNotEmpty())
            throw CorePipeline.Unsupported("runtime helper $helperName conflicts with a mapped method")
        synchronized(states) { targetSet(states.getValue(binary)).add(caller) }
    }

    const val initializerHelper = "nia\$initializeRuntime"
    fun initializationCall(binary: BinaryFile, caller: String, owner: String): String {
        check(contains(binary, owner))
        registerHelperUser(binary, caller, initializerHelper) { it.initializationUsers }
        // Class initialization does not require source-level access to the
        // initialized class. A class literal would reject package-private and
        // private framework owners even when their native initializer is known.
        return "$initializerHelper(\"${io.vlinx.image.analyzer.util.StringUtils.unEscapeString(owner)}\")"
    }
    fun needsInitializationHelper(binary: BinaryFile, owner: String): Boolean = synchronized(states) {
        owner in states[binary]?.initializationUsers.orEmpty()
    }

    const val classHelper = "nia\$class"
    fun classLookupCall(binary: BinaryFile, caller: String, descriptorName: String): String {
        registerHelperUser(binary, caller, classHelper) { it.classUsers }
        return "$classHelper(\"${io.vlinx.image.analyzer.util.StringUtils.unEscapeString(descriptorName)}\")"
    }
    fun needsClassHelper(binary: BinaryFile, owner: String): Boolean = synchronized(states) {
        owner in states[binary]?.classUsers.orEmpty()
    }

    // The one-argument Class.forName uses this generated caller's defining
    // loader, just like resolving a class reference here, not the thread context
    // loader. Preserve the initialization operation and its failure at this site.
    val initializerDeclaration = """
        private static void $initializerHelper(java.lang.String name) {
            try {
                java.lang.Class.forName(name);
            } catch (java.lang.ClassNotFoundException missing) {
                java.lang.NoClassDefFoundError failure = new java.lang.NoClassDefFoundError(name);
                failure.initCause(missing);
                throw failure;
            }
        }
    """.trimIndent()

    // Class literals do not trigger <clinit>; initialize = false preserves that while
    // bypassing package/protected source visibility for known dependency types.
    val classLookupDeclaration = """
        @SuppressWarnings("rawtypes")
        private static java.lang.Class $classHelper(java.lang.String name) {
            try {
                return java.lang.Class.forName(name, false, java.lang.invoke.MethodHandles.lookup().lookupClass().getClassLoader());
            } catch (java.lang.ClassNotFoundException missing) {
                java.lang.NoClassDefFoundError failure = new java.lang.NoClassDefFoundError(name);
                failure.initCause(missing);
                throw failure;
            }
        }
    """.trimIndent()

    fun writeManifest(binary: BinaryFile, output: Path) {
        val state = synchronized(states) { states[binary] } ?: return
        state.index.verify()
        val manifest = mapOf("mode" to "external-jvm-runtime", "runtimeJavaVersion" to Runtime.version().toString(),
            "dependencies" to state.index.artifacts,
            "bindings" to state.bindings.sortedWith(compareBy({ it.target }, { it.kind }, { it.descriptor })),
            "scope" to "These JAR implementations are reused, not restored from the native image.")
        Files.writeString(output.resolve("runtime-dependencies.json"), io.vlinx.configutils.JSONUtils.toJson(manifest), CREATE_NEW)
    }

    private fun digest(path: Path): String {
        val digest = MessageDigest.getInstance("SHA-256")
        Files.newInputStream(path).use { input ->
            val buffer = ByteArray(65536)
            while (true) { val count = input.read(buffer); if (count < 0) break; digest.update(buffer, 0, count) }
        }
        return java.util.HexFormat.of().formatHex(digest.digest())
    }
}
