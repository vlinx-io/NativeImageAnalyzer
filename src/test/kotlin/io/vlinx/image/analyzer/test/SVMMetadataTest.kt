package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.meta.svm.SVMHeapScanner
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.image.analyzer.meta.svm.SVMCodeInfoDecoder
import org.junit.jupiter.api.Test
import java.io.File


/**
 * SVM 元数据提取功能测试。
 *
 * 测试从 NativeImage 二进制文件的堆中提取 ImageCodeInfo 元数据，
 * 包括方法表解码和地址→方法名映射。
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class SVMMetadataTest {

    // MachO aarch64 样本
    private val aarch64SamplePath = "./output/bin/hello-aarch64"

    // MachO amd64 样本
    private val amd64SamplePath = "./output/bin/hello-x86_64"

    @Test
    fun testScanHeapForImageCodeInfo() {
        val path = aarch64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing SVMHeapScanner with $path ===")
        val binaryFile = Aarch64BinaryFile(path)

        val scanner = SVMHeapScanner(binaryFile)
        val offset = scanner.findImageCodeInfo()

        if (offset != null) {
            println("✅ ImageCodeInfo found at heap offset 0x${offset.toString(16)}")
        } else {
            println("❌ ImageCodeInfo not found in heap")
        }

        binaryFile.quitR2pipe()
    }

    @Test
    fun testProbeImageCodeInfoFields() {
        val path = aarch64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing ImageCodeInfo field probing with $path ===")
        val binaryFile = Aarch64BinaryFile(path)

        val scanner = SVMHeapScanner(binaryFile)
        val fields = scanner.probeAndExtractFields()

        if (fields != null) {
            println("✅ ImageCodeInfo fields extracted:")
            println("  hasMethodTable: ${fields.hasMethodTable}")
            println("  classNames: ${fields.classNames.size} entries")
            fields.classNames.take(10).forEachIndexed { i, name ->
                println("    [$i] $name")
            }
            println("  memberNames: ${fields.memberNames.size} entries")
            fields.memberNames.take(10).forEachIndexed { i, name ->
                println("    [$i] $name")
            }
            println("  methodTable: ${fields.methodTableData.size} bytes")
            println("  codeInfoIndex: ${fields.codeInfoIndex.size} bytes")
            println("  codeInfoEncodings: ${fields.codeInfoEncodings.size} bytes")
            println("  frameInfoEncodings: ${fields.frameInfoEncodings.size} bytes")
            println("  methodTableFirstId: ${fields.methodTableFirstId}")
        } else {
            println("❌ Failed to extract ImageCodeInfo fields")
        }

        binaryFile.quitR2pipe()
    }

    @Test
    fun testRawFieldDump() {
        val path = aarch64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Raw field dump of ImageCodeInfo ===")
        val binaryFile = Aarch64BinaryFile(path)

        val scanner = SVMHeapScanner(binaryFile)
        val offset = scanner.findImageCodeInfo()!!
        println("ImageCodeInfo at heap offset 0x${offset.toString(16)}")
        println("svmHeapSize = 0x${binaryFile.svmHeapSize.toString(16)}")

        // Dump raw 4-byte values at every 4-byte offset from +0 to +120
        val heapBase = binaryFile.svmHeapAddr - binaryFile.getHeapBaseOffset()
        for (fieldOff in 0..120 step 4) {
            val addr = heapBase + offset + fieldOff
            val buf = binaryFile.readMemory(addr, 4)
            val rawInt = io.vlinx.image.analyzer.util.LEByteUtils.toInt(buf)
            val rawUnsigned = rawInt.toLong().and(0xFFFFFFFFL)
            val decompressed = rawUnsigned * 8
            val hexStr = "0x${rawUnsigned.toString(16).padStart(8, '0')}"

            // Try to identify what this points to
            var info = ""
            if (rawUnsigned != 0L && decompressed > 0 && decompressed < binaryFile.svmHeapSize) {
                try {
                    val targetAddr = heapBase + decompressed
                    val targetBuf = binaryFile.readMemory(targetAddr, 4)
                    val targetHub = io.vlinx.image.analyzer.util.LEByteUtils.toInt(targetBuf)
                    var hubOffset = targetHub.toLong()
                    hubOffset = hubOffset.shr(5)
                    hubOffset = hubOffset.shl(3)
                    info += " [targetHub=0x${targetHub.toLong().and(0xFFFFFFFFL).toString(16)}, hubOff=0x${hubOffset.toString(16)}]"
                    if (hubOffset > 0 && hubOffset < binaryFile.svmHeapSize) {
                        // Try to read hub class name
                        val hubAddr = heapBase + hubOffset
                        val nameRaw = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                            binaryFile.readMemory(hubAddr + io.vlinx.image.analyzer.constants.Constants.HUB_NAME_PTR_OFFSET, 4)
                        )
                        val nameOffset = nameRaw.toLong().and(0xFFFFFFFFL) * 8
                        if (nameOffset > 0 && nameOffset < binaryFile.svmHeapSize) {
                            // Read string
                            val strAddr = heapBase + nameOffset
                            val valueRaw = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                                binaryFile.readMemory(strAddr + 4, 4)
                            )
                            val valueOffset = valueRaw.toLong().and(0xFFFFFFFFL) * 8
                            if (valueOffset > 0 && valueOffset < binaryFile.svmHeapSize) {
                                val baAddr = heapBase + valueOffset
                                val len = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                                    binaryFile.readMemory(baAddr + 4, 4)
                                )
                                if (len in 1..500) {
                                    val str = String(binaryFile.readMemory(baAddr + 8, len))
                                    info = " → $str"

                                    // If it's an array, read length
                                    if (str.startsWith("[")) {
                                        val arrayLen = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                                            binaryFile.readMemory(targetAddr + 4, 4)
                                        )
                                        info += "[$arrayLen]"
                                    }
                                }
                            }
                        }
                    }
                } catch (_: Throwable) { }
            } else if (rawUnsigned != 0L) {
                info = " (outside heap)"
            }

            println("  +${fieldOff.toString().padStart(3)}: $hexStr (raw=$rawInt, decompressed=0x${decompressed.toString(16)})$info")
        }

        // Also investigate specific offsets more carefully
        println("\n=== Deep inspection of +56 and +84 ===")
        println("memorySize = 0x${binaryFile.getMemorySize().toString(16)}")
        for (fieldOff in listOf(56, 84)) {
            val addr = heapBase + offset + fieldOff
            val buf = binaryFile.readMemory(addr, 4)
            val rawInt = io.vlinx.image.analyzer.util.LEByteUtils.toInt(buf)
            val rawUnsigned = rawInt.toLong().and(0xFFFFFFFFL)
            val decompressed = rawUnsigned * 8
            println("\n+${fieldOff}: rawUnsigned=0x${rawUnsigned.toString(16)}, decompressed=0x${decompressed.toString(16)}")
            // Check if address is readable in memory (use heapBase + decompressed)
            val targetAddr = heapBase + decompressed
            println("  targetAddr=0x${targetAddr.toString(16)}, memSize=0x${binaryFile.getMemorySize().toString(16)}")
            if (targetAddr > 0 && targetAddr + 16 < binaryFile.getMemorySize()) {
                val targetData = binaryFile.readMemory(targetAddr, 16)
                print("  Target bytes: ")
                targetData.forEach { print("${String.format("%02x", it)} ") }
                println()
                val targetHubRaw = io.vlinx.image.analyzer.util.LEByteUtils.toInt(targetData.sliceArray(0..3))
                println("  Target hub raw: 0x${targetHubRaw.toLong().and(0xFFFFFFFFL).toString(16)}")
                val hubOff = (targetHubRaw.toLong().shr(5)).shl(3)
                println("  Hub offset: 0x${hubOff.toString(16)}")
                if (hubOff > 0 && hubOff < binaryFile.getMemorySize()) {
                    val hubAddr = heapBase + hubOff
                    if (hubAddr + 40 < binaryFile.getMemorySize()) {
                        // Read name pointer from hub
                        val nameRaw = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                            binaryFile.readMemory(hubAddr + io.vlinx.image.analyzer.constants.Constants.HUB_NAME_PTR_OFFSET, 4)
                        )
                        val nameOffset = nameRaw.toLong().and(0xFFFFFFFFL) * 8
                        println("  Name offset: 0x${nameOffset.toString(16)}")
                        if (nameOffset > 0) {
                            val strAddr = heapBase + nameOffset
                            if (strAddr + 8 < binaryFile.getMemorySize()) {
                                val valueRaw = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                                    binaryFile.readMemory(strAddr + 4, 4)
                                )
                                val valueOffset = valueRaw.toLong().and(0xFFFFFFFFL) * 8
                                if (valueOffset > 0) {
                                    val baAddr = heapBase + valueOffset
                                    if (baAddr + 8 < binaryFile.getMemorySize()) {
                                        val len = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                                            binaryFile.readMemory(baAddr + 4, 4)
                                        )
                                        if (len in 1..500) {
                                            val str = String(binaryFile.readMemory(baAddr + 8, len))
                                            println("  Hub class name: $str")
                                            // If it's an array, read length
                                            if (str.startsWith("[")) {
                                                val arrayLen = io.vlinx.image.analyzer.util.LEByteUtils.toInt(
                                                    binaryFile.readMemory(targetAddr + 4, 4)
                                                )
                                                println("  Array length: $arrayLen")
                                            }
                                        } else {
                                            println("  Name len=$len (invalid)")
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                println("  Address not readable (targetAddr=0x${targetAddr.toString(16)})")
            }
        }

        binaryFile.quitR2pipe()
    }

    @Test
    fun testDecodeMethodTable() {
        val path = aarch64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing field extraction and frame info decoding with $path ===")
        val binaryFile = Aarch64BinaryFile(path)

        val scanner = SVMHeapScanner(binaryFile)
        val fields = scanner.probeAndExtractFields()

        if (fields == null) {
            println("❌ Cannot extract ImageCodeInfo fields")
            binaryFile.quitR2pipe()
            return
        }

        println("hasMethodTable: ${fields.hasMethodTable}")
        println("frameInfoSourceClasses: ${fields.classNames.size} entries")
        println("frameInfoSourceMethodNames: ${fields.memberNames.size} entries")
        println("codeInfoEncodings: ${fields.codeInfoEncodings.size} bytes")
        println("frameInfoEncodings: ${fields.frameInfoEncodings.size} bytes")

        // 使用 SVMCodeInfoDecoder 解码方法入口点
        val codeStartAddr = when (binaryFile.binType) {
            io.vlinx.image.analyzer.constants.Constants.BinType.MACHO ->
                binaryFile.svmCodeSection + 0x100000000L
            else -> binaryFile.svmCodeSection
        }

        val decoder = SVMCodeInfoDecoder(
            codeInfoIndex = fields.codeInfoIndex,
            codeInfoEncodings = fields.codeInfoEncodings,
            frameInfoEncodings = fields.frameInfoEncodings,
            codeStartAddr = codeStartAddr
        )

        val entryPoints = decoder.extractMethodEntryPoints()
        println("\n✅ Extracted ${entryPoints.size} method entry points")

        // 展示 sourceClassIndex / sourceMethodNameIndex → (className, methodName) 的映射
        println("\nSample decoded entry points:")
        entryPoints.take(30).forEach { ep ->
            val classIdx = ep.sourceClassIndex
            val nameIdx = ep.sourceMethodNameIndex
            val className = if (classIdx in fields.classNames.indices) fields.classNames[classIdx] else "?"
            val methodName = if (nameIdx in fields.memberNames.indices) fields.memberNames[nameIdx] else "?"
            println("  IP=0x${ep.absoluteAddress.toString(16)}, " +
                    "classIdx=$classIdx, nameIdx=$nameIdx → $className.$methodName")
        }

        // 统计信息
        val resolvedCount = entryPoints.count { it.sourceClassIndex >= 0 && it.sourceMethodNameIndex >= 0 }
        println("\nResolved: $resolvedCount / ${entryPoints.size}")

        val uniqueClasses = fields.classNames.filter { it.isNotBlank() }.toSet()
        val uniqueMethods = fields.memberNames.filter { it.isNotBlank() }.toSet()
        println("Unique classes: ${uniqueClasses.size}")
        println("Unique method names: ${uniqueMethods.size}")

        binaryFile.quitR2pipe()
    }

    @Test
    fun testBuildMethodMapping() {
        val path = aarch64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing SVMMethodMapping with $path ===")
        val binaryFile = Aarch64BinaryFile(path)

        val mapping = SVMMethodMapping(binaryFile)
        val count = mapping.build()

        println("✅ Built method mapping: $count address mappings")

        val mapped = mapping.getMappedMethods()
        println("Mapped methods (first 30):")
        mapped.entries.take(30).forEach { (addr, info) ->
            println("  0x${addr.toString(16)}: ${info.qualifiedName}")
        }

        println("\nTotal address mappings: ${mapped.size}")

        // 测试地址查找
        if (mapped.isNotEmpty()) {
            val firstAddr = mapped.keys.first()
            val info = mapping.getMethodInfo(firstAddr)
            println("\nLookup test:")
            println("  addr=0x${firstAddr.toString(16)} → ${info?.qualifiedName}")
        }

        binaryFile.quitR2pipe()
    }

    @Test
    fun testIntegratedGetMethod() {
        val path = aarch64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing integrated getMethod() with SVM mapping ===")
        val binaryFile = Aarch64BinaryFile(path)

        // 先初始化 SVM 映射
        val count = binaryFile.initSvmMapping()
        println("SVM mapping initialized: $count method addresses")

        // 获取 Java main 地址
        val javaMainAddr = binaryFile.getJavaMainAddr()
        println("Java main addr: 0x${javaMainAddr.toString(16)}")

        // 尝试获取 main 方法
        val mainMethod = binaryFile.getMethod(javaMainAddr)
        if (mainMethod != null) {
            println("Main method name: ${mainMethod.name}")
        }

        // 打印一些 SVM 映射信息
        val mapping = binaryFile.svmMapping()
        val mapped = mapping.getMappedMethods()
        println("\nSample SVM-resolved methods:")
        mapped.entries.take(20).forEach { (addr, info) ->
            println("  0x${addr.toString(16)}: ${info.qualifiedName}")
        }

        binaryFile.quitR2pipe()
    }

    @Test
    fun testAmd64SvmMapping() {
        val path = amd64SamplePath
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing SVMMethodMapping with AMD64 binary ===")
        val binaryFile = Amd64BinaryFile(path)

        val mapping = SVMMethodMapping(binaryFile)
        val count = mapping.build()

        println("✅ Built method mapping: $count address mappings")

        val mapped = mapping.getMappedMethods()
        println("Mapped methods (first 20):")
        mapped.entries.take(20).forEach { (addr, info) ->
            println("  0x${addr.toString(16)}: ${info.qualifiedName}")
        }

        println("\nTotal address mappings: ${mapped.size}")

        binaryFile.quitR2pipe()
    }

    @Test
    fun debugMethodLookupNearAddress() {
        val path = "./output/bin/hello-normal"
        if (!File(path).exists()) {
            println("SKIP: hello-normal not found")
            return
        }

        println("=== Debug method lookup for hello-normal ===")
        val binaryFile = Aarch64BinaryFile(path)

        val mapping = SVMMethodMapping(binaryFile)
        val count = mapping.build()
        println("Built $count address mappings")

        // The call target that resolves incorrectly
        val targetAddr = 0x10012f170L
        println("\n--- Looking up target address 0x${targetAddr.toString(16)} ---")

        val info = mapping.getMethodInfo(targetAddr)
        if (info != null) {
            println("getMethodInfo result: ${info.qualifiedName} at 0x${info.address.toString(16)}")
            println("  distance: ${targetAddr - info.address} bytes")
        } else {
            println("getMethodInfo returned null")
        }

        // Show all mapped methods near the target address
        val mapped = mapping.getMappedMethods()
        val nearby = mapped.entries
            .filter { Math.abs(it.key - targetAddr) < 0x2000 }
            .sortedBy { it.key }

        println("\n--- Methods within ±0x2000 of target ---")
        nearby.forEach { (addr, mi) ->
            val diff = addr - targetAddr
            val marker = if (addr <= targetAddr && (nearby.firstOrNull { it.key > targetAddr }?.key ?: Long.MAX_VALUE) > addr) "*" else " "
            println("  $marker 0x${addr.toString(16)} (${if (diff >= 0) "+" else ""}$diff): ${mi.qualifiedName}")
        }

        // Also check: what is the java main address for reference
        val mainAddr = binaryFile.getJavaMainAddr()
        println("\n--- Reference points ---")
        println("  Java main addr: 0x${mainAddr.toString(16)}")
        println("  svmCodeSection: 0x${binaryFile.svmCodeSection.toString(16)}")
        println("  codeStartAddr:  0x${(binaryFile.svmCodeSection + 0x100000000L).toString(16)}")

        // Verify array contents: check first 5 methods with both same-index and cross-index lookups
        val scanner = SVMHeapScanner(binaryFile)
        val fields = scanner.probeAndExtractFields()
        if (fields != null) {
            println("\n--- Array verification ---")
            println("  classNames.size = ${fields.classNames.size}")
            println("  memberNames.size = ${fields.memberNames.size}")

            // Check specific indices from the first decoded entries
            val testIndices = listOf(1325, 2808, 492, 36, 808, 21, 1910, 2, 5, 4221, 426)
            for (idx in testIndices) {
                val cls = if (idx < fields.classNames.size) fields.classNames[idx] else "OUT_OF_RANGE"
                val mem = if (idx < fields.memberNames.size) fields.memberNames[idx] else "OUT_OF_RANGE"
                println("  [$idx] class='$cls', method='$mem'")
            }

            // Search for known method names
            val printlnIdx = fields.memberNames.indexOfFirst { it == "println" }
            val mainIdx = fields.memberNames.indexOfFirst { it == "main" }
            val runIdx = fields.memberNames.indexOfFirst { it == "run" }
            println("\n  'println' at memberNames[$printlnIdx]")
            println("  'main' at memberNames[$mainIdx]")
            println("  'run' at memberNames[$runIdx]")
            if (printlnIdx >= 0 && printlnIdx < fields.classNames.size) {
                println("  classNames[$printlnIdx] = '${fields.classNames[printlnIdx]}'")
            }
            if (mainIdx >= 0 && mainIdx < fields.classNames.size) {
                println("  classNames[$mainIdx] = '${fields.classNames[mainIdx]}'")
            }

            // Check what's near the _main symbol (0x100039e50)
            val mainSymAddr = 0x100039e50L
            val nearMain = mapped.entries
                .filter { Math.abs(it.key - mainSymAddr) < 0x200 }
                .sortedBy { it.key }
            println("\n--- Methods near _main (0x${mainSymAddr.toString(16)}) ---")
            nearMain.forEach { (addr, mi) ->
                println("  0x${addr.toString(16)}: ${mi.qualifiedName}")
            }

            // Also check near the println target
            val printlnAddr = 0x10012f170L
            val nearPrintln = mapped.entries
                .filter { Math.abs(it.key - printlnAddr) < 0x200 }
                .sortedBy { it.key }
            println("\n--- Methods near println target (0x${printlnAddr.toString(16)}) ---")
            nearPrintln.forEach { (addr, mi) ->
                println("  0x${addr.toString(16)}: ${mi.qualifiedName}")
            }
        }

        binaryFile.quitR2pipe()
    }

    @Test
    fun testInlineStackExtraction() {
        val path = "./output/bin/array-x86_64"
        if (!File(path).exists()) {
            println("SKIP: sample binary not found at $path")
            return
        }

        println("=== Testing Inline Stack Extraction with $path ===")
        val binaryFile = Amd64BinaryFile(path)

        val mapping = SVMMethodMapping(binaryFile)
        val count = mapping.build()
        println("✅ Built method mapping: $count address mappings")

        // testArray2 地址范围: 0x1000012e0 - 0x100001520
        val testArray2Start = 0x1000012e0L
        val testArray2End = 0x100001520L

        println("\n=== Inline stacks for testArray2 (0x${testArray2Start.toString(16)} - 0x${testArray2End.toString(16)}) ===")
        val inlineStacks = mapping.getInlineStacksForRange(testArray2Start, testArray2End)
        println("Found ${inlineStacks.size} IPs with inlined methods")

        for ((addr, stack) in inlineStacks) {
            println("  IP 0x${addr.toString(16)}:")
            stack.forEachIndexed { idx, frame ->
                val prefix = if (idx == 0) "    → " else "      "
                println("$prefix[${idx}] ${frame.qualifiedName} :${frame.sourceLineNumber}")
            }
        }

        // 也检查所有 IP 条目
        val allEntries = mapping.getAllIPEntries()
        val entriesInRange = allEntries.filter { it.absoluteAddress in testArray2Start until testArray2End }
        println("\n=== All IP entries in testArray2 range: ${entriesInRange.size} ===")
        
        for (entry in entriesInRange) {
            val dec = mapping.getInlineStack(entry.absoluteAddress)
            val stackStr = dec?.joinToString(" → ") { it.shortQualifiedName } ?: "(single frame)"
            val marker = if (entry.isMethodStart) " [METHOD_START]" else ""
            val frameCount = dec?.size ?: 0
            println("  0x${entry.absoluteAddress.toString(16)}: [$frameCount frames] $stackStr$marker")
        }

        // 验证关键内联栈
        val inlinedEntries = entriesInRange.filter {
            val stack = mapping.getInlineStack(it.absoluteAddress)
            stack != null && stack.size > 1
        }
        println("\n✅ Found ${inlinedEntries.size} IPs with inlined methods (total ${entriesInRange.size} IPs)")
        assert(inlinedEntries.isNotEmpty()) { "Should find at least one inlined method IP in testArray2" }

        // 也测试其他方法的内联栈
        println("\n=== Checking all methods for inline stacks ===")
        val methods = mapping.getMappedMethods()
        for ((addr, info) in methods) {
            val nextAddr = methods.entries.firstOrNull { it.key > addr }?.key ?: (addr + 0x10000)
            val stacks = mapping.getInlineStacksForRange(addr, nextAddr)
            if (stacks.isNotEmpty()) {
                println("  ${info.qualifiedName} (0x${addr.toString(16)}): ${stacks.size} inlined IPs")
                stacks.entries.take(3).forEach { (ipAddr, stack) ->
                    println("    0x${ipAddr.toString(16)}: ${stack.joinToString(" → ") { it.shortQualifiedName }}")
                }
            }
        }

        binaryFile.quitR2pipe()
    }
}
