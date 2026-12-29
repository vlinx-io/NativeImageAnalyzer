package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.logging.Logger
import java.io.File
import java.util.WeakHashMap

/**
 * Binary-proved runtime profile of a GraalVM Native Image executable.
 *
 * Extracts SubstrateVM `com.oracle.svm.core.VM.*` inspection metadata alongside structural
 * binary facts (GC implementation class, reference compression, `ImageCodeInfo` layout, and
 * hidden-lambda naming style) for startup diagnostics, `PlatformJdk` matching, and early
 * compatibility warnings.
 */
object ImageRuntimeProfile {

    data class Profile(
        val vmVersion: String?,
        val javaVersion: String?,
        val javaRuntimeVersion: String?,
        val targetPlatform: String?,
        val arch: String,
        val gcMode: String,
        val compressedRefs: Boolean?,
        val codeInfoLayout: String,
        val lambdaNaming: String
    ) {
        val javaMajor: Int?
            get() = (javaVersion ?: javaRuntimeVersion)?.substringBefore('.')?.toIntOrNull()

        fun summary(): String = buildString {
            append(vmVersion ?: javaVersion?.let { "GraalVM/Java $it" } ?: "GraalVM (version unknown)")
            append(" | arch=").append(targetPlatform ?: arch)
            append(" | gc=").append(gcMode)
            compressedRefs?.let { append(if (it) " | compressed-refs" else " | uncompressed-refs") }
            append(" | codeInfo=").append(codeInfoLayout)
            append(" | lambda=").append(lambdaNaming)
        }
    }

    private val cache = WeakHashMap<BinaryFile, Profile>()

    private val VM_KEY_REGEX = Regex("com\\.oracle\\.svm\\.core\\.VM=([\\x20-\\x7E]{3,96})")
    private val JAVA_VER_KEY_REGEX = Regex("com\\.oracle\\.svm\\.core\\.VM\\.Java\\.Version=([\\x20-\\x7E]{1,32})")
    private val TARGET_PLATFORM_REGEX = Regex("com\\.oracle\\.svm\\.core\\.VM\\.Target\\.Platform=([\\x20-\\x7E]{3,80})")
    private val RUNTIME_VER_LTS_REGEX = Regex("(\\d+\\.\\d+\\.\\d+(?:\\.\\d+)?\\+\\d+)-LTS")
    private val RUNTIME_VER_JVMCI_REGEX = Regex("(\\d+\\.\\d+\\.\\d+(?:\\.\\d+)?\\+\\d+)(?:-[A-Za-z0-9]+)*-jvmci-")
    private val BANNER_GC_REGEX = Regex("\\((serial gc|g1 gc|epsilon gc),\\s*(compressed references|uncompressed references)\\)", RegexOption.IGNORE_CASE)

    fun of(binary: BinaryFile): Profile = synchronized(cache) {
        cache[binary]?.let { return it }
        val profile = probe(binary)
        cache[binary] = profile
        profile
    }

    fun logStartupProfile(binary: BinaryFile) {
        val profile = of(binary)
        Logger.INFO("Image runtime profile: ${profile.summary()}")
        if (profile.arch !in setOf("amd64", "aarch64")) {
            Logger.WARN("Unsupported architecture '${profile.arch}': core decompilation pipeline currently targets amd64 and aarch64")
        }
        if (profile.gcMode != "Serial GC" && profile.gcMode != "unknown") {
            Logger.WARN("Non-default GC detected (${profile.gcMode}): full E2E pipeline is currently verified on Serial GC")
        }
        if (profile.compressedRefs == false) {
            Logger.WARN("Uncompressed references detected: full E2E pipeline is currently verified with compressed references")
        }
        val major = profile.javaMajor
        if (major != null && major !in setOf(21, 25)) {
            Logger.WARN("Detected Java major version $major (${profile.vmVersion ?: profile.javaVersion}): full E2E pipeline is currently verified on GraalVM 21 and 25")
        }
    }

    private fun probe(binary: BinaryFile): Profile {
        val text = try {
            String(File(binary.filePath).readBytes(), Charsets.ISO_8859_1)
        } catch (_: Throwable) {
            ""
        }

        val vmVersion = VM_KEY_REGEX.find(text)?.groupValues?.get(1)?.trim()
        val javaVersion = JAVA_VER_KEY_REGEX.find(text)?.groupValues?.get(1)?.trim()
        val javaRuntimeVersion = RUNTIME_VER_LTS_REGEX.find(text)?.groupValues?.get(1)
            ?: RUNTIME_VER_JVMCI_REGEX.find(text)?.groupValues?.get(1)
            ?: javaVersion
        val targetPlatform = TARGET_PLATFORM_REGEX.find(text)?.groupValues?.get(1)
            ?.substringAfter('$')
            ?.trim()

        val arch = when (binary) {
            is Amd64BinaryFile -> "amd64"
            is Aarch64BinaryFile -> "aarch64"
            else -> "unknown"
        }

        val mapping = binary.svmMapping()
        val classNames = mapping.getCodeInfoFields()?.classNames
        val codeInfoLayout = when (mapping.getCodeInfoFields()?.hasMethodTable) {
            false -> "v21"
            true -> "methodTable"
            null -> "unknown"
        }

        val gcFromClasses = classNames?.let { names ->
            when {
                names.any { "G1Heap" in it || it.startsWith("com.oracle.svm.core.graal.g1.") || it.startsWith("com.oracle.svm.core.gc.g1.") } -> "G1 GC"
                names.any { "EpsilonHeap" in it } -> "Epsilon GC"
                names.any { it == "com.oracle.svm.core.genscavenge.HeapImpl" || it == "com.oracle.svm.core.genscavenge.SerialHeap" } -> "Serial GC"
                else -> null
            }
        }
        val bannerMatch = BANNER_GC_REGEX.find(text)
        val gcMode = gcFromClasses ?: bannerMatch?.groupValues?.get(1)?.let { raw ->
            when (raw.lowercase()) {
                "serial gc" -> "Serial GC"
                "g1 gc" -> "G1 GC"
                "epsilon gc" -> "Epsilon GC"
                else -> raw
            }
        } ?: "unknown"

        val compressedRefs = bannerMatch?.groupValues?.get(2)?.let { raw ->
            !raw.startsWith("uncompressed", ignoreCase = true)
        } ?: if (binary.getHeapBaseOffset() != 0L) true else null

        val lambdaNaming = if (classNames != null) {
            val hasSlash = classNames.any { "\$\$Lambda/" in it }
            val hasDollar = classNames.any { "\$\$Lambda\$" in it }
            when {
                hasSlash && hasDollar -> "mixed(\$\$Lambda/+\$\$Lambda\$)"
                hasSlash -> "\$\$Lambda/0x..."
                hasDollar -> "\$\$Lambda\$..."
                else -> "none"
            }
        } else "unknown"

        return Profile(
            vmVersion = vmVersion,
            javaVersion = javaVersion,
            javaRuntimeVersion = javaRuntimeVersion,
            targetPlatform = targetPlatform,
            arch = arch,
            gcMode = gcMode,
            compressedRefs = compressedRefs,
            codeInfoLayout = codeInfoLayout,
            lambdaNaming = lambdaNaming
        )
    }
}
