package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.comm.Client
import io.vlinx.logging.Logger
import picocli.CommandLine
import picocli.CommandLine.Command
import picocli.CommandLine.Option
import picocli.CommandLine.Parameters
import kotlin.system.exitProcess


/**
 * NativeImageAnalyzer - GraalVM Native Image 反编译工具
 *
 * 使用方式:
 *   native-image-analyzer <path>                         分析main方法
 *   native-image-analyzer <path> -a 0x1234               分析指定地址的方法
 *   native-image-analyzer <path> --analyze-all            分析所有用户方法
 *   native-image-analyzer <path> --analyze-all -o outdir  批量输出到目录
 *   native-image-analyzer <path> --analyze-class com.example.Foo  分析指定类
 *   native-image-analyzer <path> --analyze-class com.example.**   分析指定包
 *   native-image-analyzer <path> --ir0               输出IR0中间表示
 *   native-image-analyzer <path> --ir1               输出IR1中间表示
 *   native-image-analyzer <path> --ir2               输出IR2中间表示
 *   native-image-analyzer <path> --all               输出所有阶段
 *
 * @author vlinx <vlinx@vlinx.io>
 */

@Command(
    name = "native-image-analyzer",
    mixinStandardHelpOptions = true,
    version = ["NativeImageAnalyzer 0.0.3"],
    description = ["Decompile GraalVM Native Image binaries back to Java code"]
)
class Main : Runnable {

    @Parameters(index = "0", description = ["Path to the native image binary file"])
    lateinit var filePath: String

    @Option(names = ["-a", "--address"], description = ["Analyze method at specific address (hex, e.g. 0x1234)"])
    var methodAddress: String? = null

    @Option(names = ["--ir0"], description = ["Show IR0 (low-level) output"])
    var showIR0 = false

    @Option(names = ["--ir1"], description = ["Show IR1 (high-level) output"])
    var showIR1 = false

    @Option(names = ["--ir2"], description = ["Show IR2 (semantic structuring) output"])
    var showIR2 = false

    @Option(names = ["--all"], description = ["Show all analysis phases"])
    var showAll = false

    @Option(names = ["--brief"], description = ["Show brief output (without address info)"])
    var brief = false

    @Option(names = ["--asm"], description = ["Show raw assembly"])
    var showAsm = false

    @Option(names = ["--no-lookup"], description = ["Disable remote method name lookup"])
    var noLookup = false

    @Option(names = ["-d", "--debug"], description = ["Enable debug output"])
    var debug = false

    @Option(names = ["--dump-metadata"], description = ["Dump all extracted SVM metadata to stdout (class names, method names, address mappings)"])
    var dumpMetadata = false

    @Option(names = ["--analyze-all"], description = ["Analyze all user methods in the binary (batch mode)"])
    var analyzeAll = false

    @Option(names = ["--analyze-class"], description = ["Analyze a class/package (e.g. com.example.Foo or com.example.**); repeat for multiple scopes"])
    var analyzeClass: List<String> = emptyList()

    @Option(names = ["--output-dir", "-o"], description = ["Output directory for batch analysis results (one .java per class)"])
    var outputDir: String? = null

    @Option(names = ["--include-internal"], description = ["Include JDK/SVM internal classes in batch analysis"])
    var includeInternal = false

    @Option(names = ["--spring-boot"], description = ["Batch analyze candidate non-framework packages; AOT classes are marked, not reconstructed as configuration"])
    var springBoot = false

    @Option(names = ["--runtime-classpath"], description = ["JAR classpath reused at JVM runtime; omit their generated source skeletons and record dependency hashes"])
    var runtimeClasspath: String? = null

    @Option(names = ["--auto-classpath"], description = ["Automatically discover and bytecode-verify runtime JARs from local Maven/Gradle caches (no manual --runtime-classpath needed)"])
    var autoClasspath = false

    @Option(names = ["--maven-repo"], description = ["Local Maven/Gradle repository or JAR directory to search with --auto-classpath / --infer-dependencies (repeatable)"])
    var mavenRepos: List<String> = emptyList()

    @Option(names = ["--maven-remote"], description = ["Allow downloading candidate BOMs/POMs/JARs from Maven Central into --maven-cache-dir when missing locally (still strictly bytecode-verified)"])
    var mavenRemote = false

    @Option(names = ["--maven-cache-dir"], description = ["Local Maven cache directory used by --maven-remote (default: ~/.nia/maven-cache)"])
    var mavenCacheDir: String? = null

    @Option(names = ["--infer-dependencies"], description = ["Infer dependency metadata from the native binary alone (strictly separates proved versions/coordinates from package-only candidates)"])
    var inferDependencies = false

    @Option(names = ["--emit-project"], description = ["Export a ready-to-build Maven project (pom.xml, src/main/java, src/main/resources, run-aot.sh) into the specified directory using only verified dependencies and recovered resources"])
    var emitProjectDir: String? = null

    override fun run() {
        checkUpdateAsync()

        try {
            if (runtimeClasspath != null && autoClasspath) {
                throw IllegalArgumentException("--runtime-classpath and --auto-classpath cannot be used together")
            }
            if (runtimeClasspath != null || autoClasspath || springBoot || emitProjectDir != null) {
                require(System.getenv("NIA_CORE_EMIT") != "0") {
                    "--runtime-classpath / --auto-classpath / --emit-project cannot be used with NIA_CORE_EMIT=0"
                }
                io.vlinx.image.analyzer.core.CoreProgram.cliEnabled = true
            }
            if (runtimeClasspath != null) {
                require(outputDir != null && (analyzeAll || analyzeClass.isNotEmpty() || springBoot)) {
                    "--runtime-classpath requires batch analysis with an output directory for the dependency manifest"
                }
            }
            if (autoClasspath && !inferDependencies) {
                require(outputDir != null && (analyzeAll || analyzeClass.isNotEmpty() || springBoot)) {
                    "--auto-classpath requires batch analysis with an output directory for the dependency manifest (or use with --infer-dependencies)"
                }
            }
            if (emitProjectDir != null) {
                require(outputDir != null && (analyzeAll || analyzeClass.isNotEmpty() || springBoot)) {
                    "--emit-project requires batch analysis with -o/--output-dir"
                }
            }
            val analyzer = NativeImageAnalyzer(filePath)

            if (noLookup) {
                analyzer.disableLookup = true
            }

            analyzer.init()
            runtimeClasspath?.let { classpath ->
                require(classpath.isNotBlank() && classpath.split(java.io.File.pathSeparatorChar).none { it.isBlank() }) { "Runtime classpath contains an empty entry" }
                io.vlinx.image.analyzer.core.RuntimeDependencies.install(analyzer.binaryFile,
                    classpath.split(java.io.File.pathSeparatorChar).map { java.nio.file.Path.of(it) })
            }

            if (dumpMetadata) {
                dumpAllMetadata(analyzer)
                return
            }

            val resolvedRepoRoots = if (mavenRepos.isNotEmpty()) {
                mavenRepos.map { java.nio.file.Path.of(it) }
            } else {
                io.vlinx.image.analyzer.core.DependencyResolver.defaultRepoRoots()
            }

            val resolvedCacheDir = mavenCacheDir?.let { java.nio.file.Path.of(it) }

            if (inferDependencies) {
                val report = io.vlinx.image.analyzer.core.DependencyInference.analyze(analyzer.binaryFile)
                print(io.vlinx.image.analyzer.core.DependencyInference.formatReport(report))
                outputDir?.let { dir ->
                    val jsonPath = io.vlinx.image.analyzer.core.DependencyInference.writeJson(report, java.nio.file.Path.of(dir))
                    Logger.INFO("Wrote dependency inference report to $jsonPath")
                }
                if (autoClasspath || mavenRepos.isNotEmpty() || mavenRemote) {
                    println()
                    val resReport = io.vlinx.image.analyzer.core.DependencyResolver.resolve(
                        binary = analyzer.binaryFile,
                        repoRoots = resolvedRepoRoots,
                        excludedClassFilters = analyzeClass,
                        remoteEnabled = mavenRemote,
                        remoteCacheDir = resolvedCacheDir
                    )
                    print(io.vlinx.image.analyzer.core.DependencyResolver.formatReport(resReport))
                    outputDir?.let { dir ->
                        val jsonPath = io.vlinx.image.analyzer.core.DependencyResolver.writeJson(resReport, java.nio.file.Path.of(dir))
                        Logger.INFO("Wrote auto-classpath verification report to $jsonPath")
                    }
                }
                return
            }

            var autoClasspathReport: io.vlinx.image.analyzer.core.DependencyResolver.ResolutionReport? = null
            if (autoClasspath) {
                val resReport = io.vlinx.image.analyzer.core.DependencyResolver.resolve(
                    binary = analyzer.binaryFile,
                    repoRoots = resolvedRepoRoots,
                    excludedClassFilters = analyzeClass,
                    remoteEnabled = mavenRemote,
                    remoteCacheDir = resolvedCacheDir
                )
                autoClasspathReport = resReport
                Logger.INFO(
                    "Auto-classpath verified ${resReport.resolvedArtifacts.size} runtime JARs " +
                        "(${resReport.rejectedCandidates.size} rejected, ${resReport.ambiguousArtifacts.size} ambiguous, " +
                        "${resReport.unresolvedPackages.size} unresolved packages)"
                )
                outputDir?.let { dir ->
                    val jsonPath = io.vlinx.image.analyzer.core.DependencyResolver.writeJson(resReport, java.nio.file.Path.of(dir))
                    Logger.INFO("Wrote auto-classpath verification report to $jsonPath")
                }
                if (resReport.resolvedArtifacts.isNotEmpty()) {
                    io.vlinx.image.analyzer.core.RuntimeDependencies.install(
                        analyzer.binaryFile,
                        resReport.resolvedArtifacts.map { it.path }
                    )
                }
            }

            // 批量分析模式
            if (analyzeAll || analyzeClass.isNotEmpty() || springBoot) {
                runBatchAnalysis(analyzer, autoClasspathReport)
                return
            }

            val result = if (methodAddress != null) {
                val addr = java.lang.Long.decode(methodAddress)
                analyzer.analyzeMethodAt(addr)
            } else {
                analyzer.analyzeMain()
            }

            // 输出结果
            printResults(result)

        } catch (t: Throwable) {
            Logger.ERROR("Analysis failed: ${t.message}")
            if (debug) {
                t.printStackTrace()
            }
            exitProcess(1)
        }
    }

    /**
     * 批量分析模式：分析所有/指定类的方法
     */
    private fun runBatchAnalysis(
        analyzer: NativeImageAnalyzer,
        autoClasspathReport: io.vlinx.image.analyzer.core.DependencyResolver.ResolutionReport? = null
    ) {
        val programAnalyzer = ProgramAnalyzer(analyzer)

        var classFilters = analyzeClass

        // Spring Boot 模式：自动检测用户代码包
        if (springBoot && classFilters.isEmpty()) {
            val detector = SpringBootDetector(analyzer.binaryFile)
            val detection = detector.detect()
            if (detection.isSpringBoot) {
                Logger.INFO("Spring Boot application detected")
                if (detection.userPackages.isNotEmpty()) {
                    Logger.INFO("Candidate non-framework packages (ownership unverified): ${detection.userPackages}")
                    classFilters = detection.userPackages.map { "$it.**" }
                    Logger.INFO("Using class filters: $classFilters")
                }
                if (detection.aotClasses.isNotEmpty()) {
                    Logger.INFO("AOT-generated classes found: ${detection.aotClasses.size}")
                    if (autoClasspath || runtimeClasspath != null) {
                        val aotFilters = detection.aotClasses.filter { cls ->
                            !io.vlinx.image.analyzer.core.LambdaNames.isLambda(cls) &&
                                !cls.startsWith("[") &&
                                !io.vlinx.image.analyzer.core.RuntimeDependencies.contains(analyzer.binaryFile, cls)
                        }
                        if (aotFilters.isNotEmpty()) {
                            classFilters = (classFilters + aotFilters).distinct()
                            Logger.INFO("Including ${aotFilters.size} Spring AOT-generated classes for full AOT/runtime compilation")
                        }
                    }
                }
            } else {
                Logger.WARN("--spring-boot flag set but no Spring Boot indicators found in binary")
            }
            check(classFilters.isNotEmpty()) {
                "No candidate packages found; specify --analyze-class explicitly"
            }
        }

        val results = programAnalyzer.analyzeAll(
            additionalClassFilters = classFilters,
            includeInternal = includeInternal
        )

        if (outputDir != null) {
            val outDirFile = java.io.File(outputDir!!)
            programAnalyzer.writeResults(results, outDirFile)
            emitProjectDir?.let { projDir ->
                val mainClass = io.vlinx.image.analyzer.core.StaticFields.mainOwner(analyzer.binaryFile)
                    ?: results.firstOrNull { r -> r.methods.any { it.info.methodName == "main" } }?.className
                val exportRes = io.vlinx.image.analyzer.core.MavenProjectExporter.export(
                    sourceOutDir = outDirFile.toPath(),
                    projectDir = java.nio.file.Path.of(projDir),
                    resolutionReport = autoClasspathReport,
                    mainClass = mainClass,
                    isSpringBoot = springBoot
                )
                Logger.INFO(
                    "Exported Maven project to ${exportRes.projectDir} " +
                        "(${exportRes.javaFileCount} .java, ${exportRes.resourceFileCount} resources, " +
                        "${exportRes.dependencyCount} verified dependencies; pom=${exportRes.pomPath}, run=${exportRes.runScriptPath})"
                )
            }
        } else {
            programAnalyzer.printResults(results)
        }

        programAnalyzer.printStats(results)
    }

    /**
     * 导出从二进制文件提取的全部 SVM 元数据
     */
    private fun dumpAllMetadata(analyzer: NativeImageAnalyzer) {
        val bf = analyzer.binaryFile

        // 初始化 SVM 映射（触发完整解析）
        val mappingCount = bf.initSvmMapping()
        val mapping = bf.svmMapping()
        val fields = mapping.getFields()

        println("====================================================")
        println("  SVM Metadata Dump: $filePath")
        println("====================================================")
        println()

        // 基本信息
        println("== Binary Info ==")
        println("File: $filePath")
        println("Architecture: ${bf.getArch()}")
        println("Binary type: ${bf.binType}")
        println("Java main address: 0x${bf.getJavaMainAddr().toString(16)}")
        println()

        if (fields == null) {
            println("ERROR: Failed to extract ImageCodeInfo fields from heap")
            return
        }

        // ImageCodeInfo 位置
        println("== ImageCodeInfo ==")
        println("Heap offset: 0x${fields.imageCodeInfoOffset.toString(16)}")
        println("Has methodTable: ${fields.hasMethodTable}")
        if (fields.hasMethodTable) {
            println("MethodTable firstId: ${fields.methodTableFirstId}")
        }
        println("codeInfoIndex size: ${fields.codeInfoIndex.size} bytes")
        println("codeInfoEncodings size: ${fields.codeInfoEncodings.size} bytes")
        println("frameInfoEncodings size: ${fields.frameInfoEncodings.size} bytes")
        println("methodTable size: ${fields.methodTableData.size} bytes")
        println()

        // 统计概要
        println("== Statistics ==")
        println("Total class names: ${fields.classNames.size}")
        println("Non-blank class names: ${fields.classNames.count { it.isNotBlank() }}")
        println("Total method names: ${fields.memberNames.size}")
        println("Non-blank method names: ${fields.memberNames.count { it.isNotBlank() }}")
        println("Address mappings: $mappingCount")

        // 唯一类名/方法名统计
        val uniqueClasses = fields.classNames.filter { it.isNotBlank() }.toSet()
        val uniqueMethods = fields.memberNames.filter { it.isNotBlank() }.toSet()
        println("Unique class names: ${uniqueClasses.size}")
        println("Unique method names: ${uniqueMethods.size}")
        println()

        // 全部地址映射
        val methodMap = mapping.getMappedMethods()
        val entryPoints = mapping.getEntryPoints()

        // 构建 methodNameIndex → 所属类名集合的反向索引（基于 codeInfoEncodings 中的精确索引对）
        val methodIdxToClassNames = mutableMapOf<Int, MutableSet<String>>()
        for (ep in entryPoints) {
            val classIdx = ep.sourceClassIndex
            val methodIdx = ep.sourceMethodNameIndex
            if (classIdx < 0 || methodIdx < 0) continue
            if (classIdx < fields.classNames.size && fields.classNames[classIdx].isNotBlank()) {
                methodIdxToClassNames.getOrPut(methodIdx) { mutableSetOf() }
                    .add(fields.classNames[classIdx])
            }
        }

        // 全部类名（带索引）
        println("== All Class Names (frameInfoSourceClasses) ==")
        println("Format: [index] className")
        println("--------------------------------------------")
        fields.classNames.forEachIndexed { i, name ->
            if (name.isNotBlank()) {
                println("  [$i] $name")
            }
        }
        println()

        // 全部方法名（带索引 + 所属类）
        println("== All Method Names (frameInfoSourceMethodNames) ==")
        println("Format: [index] methodName  ← class1, class2, ...")
        println("---------------------------------------------------")
        fields.memberNames.forEachIndexed { i, name ->
            if (name.isNotBlank()) {
                val classes = methodIdxToClassNames[i]
                if (classes != null && classes.isNotEmpty()) {
                    val classListStr = classes.sorted().joinToString(", ")
                    println("  [$i] $name  ← $classListStr")
                } else {
                    println("  [$i] $name  ← (no address mapping)")
                }
            }
        }
        println()

        // 全部地址映射
        println("== All Address → Method Mappings ==")
        println("Format: address → className.methodName")
        println("--------------------------------------")
        methodMap.forEach { (addr, info) ->
            println("  0x${addr.toString(16)} → ${info.qualifiedName}")
        }
        println()

        // 按类名分组的方法列表
        println("== Methods Grouped by Class ==")
        println("-------------------------------")
        val byClass = methodMap.values.groupBy { it.className }
            .toSortedMap()
        byClass.forEach { (cls, methods) ->
            println("  $cls (${methods.size} methods):")
            methods.sortedBy { it.methodName }.forEach { info ->
                println("    - ${info.methodName} @ 0x${info.address.toString(16)}")
            }
        }
        println()

        println("== End of Metadata Dump ==")
    }

    private fun printResults(result: AnalysisResult) {

        if (showAsm) {
            printSection("Assembly", result.method.getASM())
        }

        if (showIR0 || showAll) {
            printSection("IR0 (Low-level IR)", if (brief) result.ir0Brief else result.ir0)
        }

        if (showIR1 || showAll) {
            printSection("IR1 (High-level IR)", if (brief) result.ir1Brief else result.ir1)
        }

        // 默认输出Java代码，除非只请求了其他格式
        if (!showIR0 && !showIR1 && !showIR2 && !showAsm) {
            printSection("Decompiled Java Code", result.javaCode)
        }

        if (showIR2 || showAll) {
            printSection("IR2 (Semantic Structuring)", if (brief) result.ir2Brief else result.ir2)
        }

        if (showAll) {
            printSection("Decompiled Java Code", result.javaCode)
        }
    }

    private fun printSection(title: String, content: String) {
        println()
        println("=== $title ===")
        println(content)
    }
}

fun main(args: Array<String>) {
    val exitCode = CommandLine(Main()).execute(*args)
    exitProcess(exitCode)
}

private fun checkUpdateAsync() {
    val thread = Thread {
        try {
            Client.checkUpdate()
        } catch (_: Throwable) {
            // ignore
        }
    }
    thread.isDaemon = true
    thread.start()
}
