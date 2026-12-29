package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes
import io.vlinx.image.analyzer.ir1.analysis.NativeReferenceParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.ir1.analysis.NativeTypeDependencies
import io.vlinx.image.analyzer.ir1.analysis.NativeReachableFields
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.util.ClassNameUtils
import io.vlinx.logging.Logger
import java.io.File


/**
 * 全程序分析器 - 批量分析二进制中所有可发现的方法
 *
 * 基于 SVMMethodMapping 枚举所有入口点，按类分组分析，
 * 通过 ClassCodeGenerator 聚合输出完整的 .java 文件。
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class ProgramAnalyzer(private val analyzer: NativeImageAnalyzer) {

    /** 调用图分析结果 */
    var callGraphSummaries: Map<Long, CallGraphAnalyzer.MethodSummary> = emptyMap()
        private set

    /** 内部 SVM/GraalVM 包前缀，默认跳过 */
    private val internalPackagePrefixes = listOf(
        "com.oracle.svm.",
        "com.sun.proxy.",
        "org.graalvm.",
        "jdk.",
        "sun.",
        "java.",
        "javax."
    )

    /** 
     * 分析结果：按类分组
     */
    data class ClassResult(
        val className: String,
        val methods: List<MethodResult>,
        val inferredFields: List<FieldLayoutAnalyzer.InferredField>,
        val typeInfo: TypeHierarchyAnalyzer.TypeInfo? = null,
        val constructors: List<RecoveredConstructor> = emptyList(),
        val fieldModifiers: Map<Int, Int> = emptyMap(),
        val methodModifiers: Map<Long, Int> = emptyMap(),
        val fieldAliases: Map<String, String> = emptyMap(),
        val reachableFields: List<NativeReachableFields.Field> = emptyList()
    )

    data class RecoveredConstructor(val parameters: List<String>, val modifiers: Int,
                                    val assignments: List<ConstructorAssignment>)
    data class ConstructorAssignment(val field: String, val parameter: Int)

    data class MethodResult(
        val info: SVMMethodMapping.MethodInfo,
        val result: AnalysisResult?,
        val error: String?
    )

    /**
     * 分析所有用户方法（排除内部包）
     *
     * @param classFilter 可选的类名过滤器（完全匹配或前缀匹配）
     * @param includeInternal 是否包含 JDK/SVM 内部类
     * @return 按类分组的分析结果
     */
    fun analyzeAll(
        classFilter: String? = null,
        includeInternal: Boolean = false,
        additionalClassFilters: List<String> = emptyList()
    ): List<ClassResult> {
        val bf = analyzer.binaryFile
        val classFilters = listOfNotNull(classFilter) + additionalClassFilters

        // 确保 SVM 映射已初始化
        val mappingCount = bf.initSvmMapping()
        Logger.INFO("SVM mapping initialized: $mappingCount method entries")

        val methodMap = bf.svmMapping().getMappedMethods().toMutableMap()
        for (wrapper in methodMap.values.toList()) {
            if (wrapper.qualifiedName != "com.oracle.svm.core.JavaMainWrapper.runCore0") continue
            val stacks = bf.svmMapping().getInlineStacksForRange(wrapper.address, bf.svmMapping().getNextMethodAddr(wrapper.address))
            val owner = io.vlinx.image.analyzer.ir1.analysis.NativeInlineMain.owner(stacks.values) ?: continue
            if (methodMap.values.any { it.className == owner && it.methodName == "main" }) continue
            val entry = SVMMethodMapping.MethodInfo(wrapper.address, owner, "main", wrapper.methodId)
            if (shouldInclude(entry, classFilters, includeInternal)) methodMap[wrapper.address] = entry
        }
        Logger.INFO("Total mapped methods: ${methodMap.size}")

        // 按类分组
        val byClass = methodMap.values
            .filter { info -> shouldInclude(info, classFilters, includeInternal) }
            .groupBy { it.className }
            .toMutableMap()

        // Include compiler-generated `$$Lambda$` classes owned by explicitly selected classes
        // so referenced SAM singletons are analyzed with their compiled methods rather than emitted as empty skeletons.
        if (classFilters.isNotEmpty()) {
            methodMap.values
                .filter { info ->
                    io.vlinx.image.analyzer.core.LambdaNames.isLambda(info.className) &&
                        info.className !in byClass &&
                        shouldIncludeClass(info.className, includeInternal) &&
                        ClassFilters.matchesAny(io.vlinx.image.analyzer.core.LambdaNames.hostOf(info.className), classFilters)
                }
                .groupBy { it.className }
                .forEach { (cls, methods) -> byClass[cls] = methods }
        }

        // 执行类型层次分析（复用一次，避免重复扫描 .svm_heap）
        val typeHierarchy = try {
            TypeHierarchyAnalyzer(bf).analyze()
        } catch (t: Throwable) {
            Logger.WARN("Type hierarchy analysis failed: ${t.message}")
            emptyMap()
        }

        // For explicit class queries, also emit type-only skeletons even when the class has
        // no independently mapped methods (for example, constructor-only helper classes).
        if (classFilters.isNotEmpty()) {
            typeHierarchy.keys
                .filter { className ->
                    !isRuntimeDependencyClass(className) &&
                        (!isGeneratedSpringProxy(className) || classFilters.any { "SpringCGLIB" in it }) &&
                        ClassFilters.matchesAny(className, classFilters)
                }
                .forEach { className -> byClass.putIfAbsent(className, emptyList()) }
        }

        // Skip compiled synthetic interface bridges when DynamicHub reflection metadata proves the
        // interface declares the method strictly as abstract (javac regenerates the bridge on compile),
        // and skip javac-synthesized canonical `java.lang.Record` equals/hashCode/toString methods.
        for ((cls, ms) in byClass.entries.toList()) {
            if (ms.isEmpty()) continue
            val filtered = ms.filterNot { mi ->
                io.vlinx.image.analyzer.core.CoreProgram.isSyntheticInterfaceBridge(bf, cls, mi.methodName) ||
                    io.vlinx.image.analyzer.core.Records.isCanonicalSyntheticMethod(bf, cls, mi.methodName, mi.address)
            }
            if (filtered.size != ms.size) byClass[cls] = filtered
        }

        val sortedByClass = byClass
            .toSortedMap()

        Logger.INFO("Classes to analyze: ${sortedByClass.size}")
        val totalMethods = sortedByClass.values.sumOf { it.size }
        Logger.INFO("Methods to analyze: $totalMethods")

        // A recovered constructor currently emits only an implicit Object
        // constructor. An unproved superclass constructor must not be invented.
        val reflectedClasses = io.vlinx.image.analyzer.ir1.analysis.NativeReflectedClasses.prepare(bf,
            sortedByClass.filterKeys { typeHierarchy[it]?.superClassName == "java.lang.Object" })
        val results = mutableListOf<ClassResult>()
        val referenceEntries = nativeReferenceEntries(sortedByClass.values.flatten())
        // Establish the emitted native ABI before lowering any caller. Otherwise
        // alphabetical method order makes main use stale, untyped callee slots.
        val coreEnabled = io.vlinx.image.analyzer.core.CoreProgram.isEnabled()
        val hubsForPrep = if (coreEnabled) io.vlinx.image.analyzer.core.Hubs.of(bf) else null
        for (info in sortedByClass.values.flatten()) {
            if (info.methodName == "main") continue
            if (coreEnabled && hubsForPrep != null && info.address in hubsForPrep.virtualMethods) continue
            try {
                val method = if (coreEnabled) bf.getCoreMethod(info.address, info.qualifiedName) else bf.getMethod(info.address, false)
                if (method != null) {
                    referenceEntries[info.address]?.let { types ->
                        method.entryParameterTypes = types
                        method.explicitNativeParameters = true
                    }
                    analyzer.prepareEntryParameters(method)
                    if (coreEnabled && method.explicitNativeParameters) {
                        bf.getMethod(info.address, false)?.let { full ->
                            full.entryParameterTypes = method.entryParameterTypes
                            full.explicitNativeParameters = true
                            full.nativeReturnType = method.nativeReturnType
                        }
                    }
                }
            } catch (t: Throwable) {
                Logger.WARN("Native entry preparation failed for ${info.qualifiedName}: ${t.message}")
            }
        }
        // 新核心：先把全部用户方法走几轮，汇总跨方法的类型事实(签名、字段类型)，再正式输出
        if (coreEnabled) io.vlinx.image.analyzer.core.CoreProgram.prepare(bf, sortedByClass.values.flatten())
        var analyzed = 0
        var failed = 0

        for ((className, methods) in sortedByClass) {
            val methodResults = mutableListOf<MethodResult>()

            for (info in methods.sortedBy { it.methodName }) {
                analyzed++
                Logger.INFO("  [$analyzed/$totalMethods] Analyzing ${info.qualifiedName} @ 0x${info.address.toString(16)}")

                try {
                    val hasCachedCore = coreEnabled && io.vlinx.image.analyzer.core.CoreProgram.cachedEmission(bf, info.address) != null
                    if (!hasCachedCore) {
                        bf.getMethod(info.address, false)?.nativeRunnableAsAnonymous = true
                        referenceEntries[info.address]?.let { types ->
                            bf.getMethod(info.address, false)?.let { method ->
                                method.entryParameterTypes = types
                                method.explicitNativeParameters = true
                            }
                        }
                    }
                    val result = analyzer.analyzeMethodByInfo(info.address, info)
                    methodResults.add(MethodResult(info, result, null))
                } catch (t: Throwable) {
                    failed++
                    val errorMsg = t.message ?: t.javaClass.simpleName
                    Logger.WARN("    FAILED: $errorMsg")
                    methodResults.add(MethodResult(info, null, errorMsg))
                }
            }

            val inferredFields = FieldLayoutAnalyzer.inferFromMethods(methodResults)
            val typeInfo = typeHierarchy[className]
            val result = ClassResult(className, methodResults, inferredFields, typeInfo)
            results.add(reflectedClasses[className]?.complete(result) ?: result)
        }

        // A class used by analyzed native code does not necessarily retain a
        // separately mapped Java method. Materialized class hubs are direct
        // data-flow evidence for these source dependencies, so emit type-only
        // skeletons for them and for their non-platform superclass chain.
        val existingClasses = results.mapTo(linkedSetOf()) { it.className }
        val pendingTypeDependencies = ArrayDeque<String>()
        results.asSequence().flatMap { result -> result.methods.asSequence() }
            .mapNotNull { it.result }
            .flatMap { analysis ->
                NativeTypeDependencies.discover(listOf(analysis.method)).asSequence()
                    .filter { className -> sourceReferencesType(analysis.javaCode, className) }
            }
            .filterTo(pendingTypeDependencies) { className ->
                className in typeHierarchy && shouldIncludeClass(className, includeInternal)
            }
        results.mapNotNull { it.typeInfo?.superClassName }
            .filterTo(pendingTypeDependencies) { className ->
                className in typeHierarchy && shouldIncludeClass(className, includeInternal)
            }
        // 新核心：输出代码里用到的用户类型(按名字出现)都要有声明，不管它有没有编译好的方法
        if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled()) {
            val facts = io.vlinx.image.analyzer.core.ProgramFacts.of(bf)
            val sources = results.flatMap { r ->
                r.methods.mapNotNull { it.result?.javaCode } + facts.constructorDeclarations(r.className)
            }
            // Heap reconstruction factories and static declarations can reference a
            // class whose constructors and methods were completely inlined.
            io.vlinx.image.analyzer.core.ProgramFacts.of(bf).heapObjects().values
                .filterTo(pendingTypeDependencies) { className ->
                    className in typeHierarchy && shouldIncludeClass(className, includeInternal)
                }
            io.vlinx.image.analyzer.core.ProgramFacts.of(bf).singletonTypes()
                .filterTo(pendingTypeDependencies) { className ->
                    className in typeHierarchy && shouldIncludeClass(className, includeInternal)
                }
            io.vlinx.image.analyzer.core.ProgramFacts.of(bf).heapObjects().values
                .filterTo(pendingTypeDependencies) { className ->
                    className in typeHierarchy && shouldIncludeClass(className, includeInternal)
                }
            io.vlinx.image.analyzer.core.StaticFields.of(bf).arrayDependencies()
                .filterTo(pendingTypeDependencies) { className ->
                    className in typeHierarchy && shouldIncludeClass(className, includeInternal)
                }
            val sourceTokens = extractIdentifierTokens(sources)
            typeHierarchy.keys.filterTo(pendingTypeDependencies) { className ->
                shouldIncludeClass(className, includeInternal) && io.vlinx.image.analyzer.core.CoreProgram.kind(className) != null &&
                    tokensReferenceType(sourceTokens, sources, className)
            }
        }
        // 新核心：用户类实现的接口也要有声明
        if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled()) results.flatMap { it.typeInfo?.interfaces.orEmpty() }
            .filterTo(pendingTypeDependencies) { className ->
                className in typeHierarchy && shouldIncludeClass(className, includeInternal) && io.vlinx.image.analyzer.core.CoreProgram.kind(className) != null
            }
        while (pendingTypeDependencies.isNotEmpty()) {
            val className = pendingTypeDependencies.removeFirst()
            if (!existingClasses.add(className)) continue
            val typeInfo = typeHierarchy[className] ?: continue
            results += ClassResult(className, emptyList(), emptyList(), typeInfo)
            // Factory bodies are emitted as constructors, outside the ordinary
            // method results. Close their dependencies as each reachable class
            // is added; a constructor can itself allocate another such class.
            if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled()) {
                val constructors = io.vlinx.image.analyzer.core.ProgramFacts.of(bf).constructorDeclarations(className)
                if (constructors.isNotEmpty()) {
                    val ctorTokens = extractIdentifierTokens(constructors)
                    typeHierarchy.keys.filterTo(pendingTypeDependencies) { dependency ->
                        dependency !in existingClasses && shouldIncludeClass(dependency, includeInternal) &&
                            io.vlinx.image.analyzer.core.CoreProgram.kind(dependency) != null &&
                            tokensReferenceType(ctorTokens, constructors, dependency)
                    }
                }
            }
            typeInfo.superClassName?.takeIf { parent ->
                parent in typeHierarchy && shouldIncludeClass(parent, includeInternal)
            }?.let(pendingTypeDependencies::addLast)
            if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled()) typeInfo.interfaces.filter { i ->
                i in typeHierarchy && shouldIncludeClass(i, includeInternal) && io.vlinx.image.analyzer.core.CoreProgram.kind(i) != null
            }.forEach(pendingTypeDependencies::addLast)
        }
        val reachableFields = NativeReachableFields.recover(bf, results, typeHierarchy)
        if (reachableFields.isNotEmpty()) {
            for (index in results.indices) {
                reachableFields[results[index].className]?.let { fields ->
                    results[index] = results[index].copy(reachableFields = fields)
                }
            }
        }
        if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled())
            for (type in io.vlinx.image.analyzer.core.ProgramFacts.of(bf).structuralTypeNames())
                if (existingClasses.add(type)) results.add(ClassResult(type, emptyList(), emptyList(), null))
        results.sortBy { it.className }

        Logger.INFO("Analysis complete: $analyzed methods analyzed, $failed failed")

        // Phase 2: 构建调用图并推断方法签名
        try {
            val cgAnalyzer = CallGraphAnalyzer()
            callGraphSummaries = cgAnalyzer.analyze(results)
        } catch (t: Throwable) {
            Logger.WARN("Call graph analysis failed: ${t.message}")
        }

        return results
    }

    /** Use native return provenance before lowering callers into textual IR.
     * Only array-only entries with unused results qualify at present. Other
     * signatures retain their existing analysis until all ABI slots are proved.
     */
    private fun nativeReferenceEntries(methods: List<SVMMethodMapping.MethodInfo>): Map<Long, Map<String, String>> {
        val binary = analyzer.binaryFile
        if (binary !is Amd64BinaryFile) return emptyMap()
        val graphs = methods.mapNotNull { info ->
            NativeStaticInitialization.graph(binary, info.address)?.let { info.address to it }
        }.toMap()
        fun name(target: Long) = binary.svmMapping().getMethodName(target)?.substringBefore('(')
        fun runtimeExit(target: Long) = NativeAllocationTypes.runtimeExit(name(target))
        val returns = graphs.mapValues { (_, graph) -> NativeAllocationTypes.forFlow(binary, graph).returnedType() }
        if (returns.values.none { it?.startsWith("[") == true }) return emptyMap()
        val calls = graphs.values.flatMap { graph -> graph.instructions.values.filter { it.op == "call" }.mapNotNull { insn ->
            NativeValueFlow.number(insn.args.first())?.let { it to NativeReferenceParameters.CallSite(graph, insn.address) }
        } }.groupBy({ it.first }, { it.second })
        return graphs.mapNotNull { (address, graph) ->
            val types = NativeReferenceParameters.discover(graph, calls[address].orEmpty(), { returns[it] },
                { runtimeExit(it) != null }) ?: return@mapNotNull null
            Logger.INFO("  Native array entry proven @ 0x${address.toString(16)}: $types")
            address to types.mapValues { ClassNameUtils.descriptorToType(it.value) }
        }.toMap()
    }

    /**
     * 将分析结果输出到目录（按包结构生成 .java 文件）
     */
    fun writeResults(results: List<ClassResult>, outputDir: File) {
        outputDir.mkdirs()
        val enumBodies = if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled())
            io.vlinx.image.analyzer.core.CoreProgram.collectEnumBodies(results) else emptySet()

        var filesWritten = 0

        for (classResult in results) {
            if (classResult.className in enumBodies) continue
            val javaCode = ClassCodeGenerator.generate(classResult, callGraphSummaries)
            val relativePath = io.vlinx.image.analyzer.core.LambdaNames.toJavaIdentifier(classResult.className)
                .replace('.', File.separatorChar) + ".java"
            val outFile = File(outputDir, relativePath)
            outFile.parentFile.mkdirs()
            outFile.writeText(javaCode)
            filesWritten++
        }

        Logger.INFO("Wrote $filesWritten .java files to ${outputDir.absolutePath}")
        val resources = io.vlinx.image.analyzer.core.ImageResources(analyzer.binaryFile).read()
        if (resources != null) {
            val count = io.vlinx.image.analyzer.core.ImageResources.write(resources, outputDir.toPath().resolve("resources"))
            Logger.INFO("Wrote $count image resource payloads; ${resources.records.size} records in resources/manifest.json")
        } else Logger.INFO("Image resource table unavailable or unsupported; no resource files emitted")
        io.vlinx.image.analyzer.core.RuntimeDependencies.writeManifest(analyzer.binaryFile, outputDir.toPath())
    }

    /**
     * 输出到控制台（逐类打印）
     */
    fun printResults(results: List<ClassResult>) {
        for (classResult in results) {
            val javaCode = ClassCodeGenerator.generate(classResult, callGraphSummaries)
            println()
            println("=== ${classResult.className} ===")
            println(javaCode)
        }

        // 打印失败摘要
        val failures = results.flatMap { cr -> cr.methods.filter { it.error != null } }
        if (failures.isNotEmpty()) {
            println()
            println("=== Analysis Failures (${failures.size}) ===")
            for (f in failures) {
                println("  ${f.info.qualifiedName} @ 0x${f.info.address.toString(16)}: ${f.error}")
            }
        }
    }

    /**
     * 打印统计信息
     */
    fun printStats(results: List<ClassResult>) {
        val totalClasses = results.size
        val totalMethods = results.sumOf { it.methods.size }
        val successMethods = results.sumOf { cr -> cr.methods.count { it.result != null } }
        val failedMethods = totalMethods - successMethods
        val classesWithOutput = results.count { cr -> cr.methods.any { it.result != null } }

        println()
        println("=== Analysis Statistics ===")
        println("  Classes found:     $totalClasses")
        println("  Classes with code: $classesWithOutput")
        println("  Methods total:     $totalMethods")
        println("  Methods success:   $successMethods")
        println("  Methods failed:    $failedMethods")
        if (totalMethods > 0) {
            println("  Success rate:      ${"%.1f".format(successMethods * 100.0 / totalMethods)}%")
        }
        if (callGraphSummaries.isNotEmpty()) {
            val withRetType = callGraphSummaries.values.count { it.returnType != null }
            val callEdges = callGraphSummaries.values.sumOf { it.callTargets.size }
            println("  Call graph edges:  $callEdges")
            println("  Inferred returns:  $withRetType")
        }
    }

    private fun isGeneratedSpringProxy(className: String): Boolean = "\$\$SpringCGLIB\$\$" in className

    private fun isRuntimeDependencyClass(className: String): Boolean {
        if (io.vlinx.image.analyzer.core.RuntimeDependencies.contains(analyzer.binaryFile, className)) return true
        val base = io.vlinx.image.analyzer.core.LambdaNames.hostOf(className).substringBefore("\$\$SpringCGLIB\$\$")
        return base != className && io.vlinx.image.analyzer.core.RuntimeDependencies.contains(analyzer.binaryFile, base)
    }

    private fun shouldInclude(
        info: SVMMethodMapping.MethodInfo,
        classFilters: List<String>,
        includeInternal: Boolean
    ): Boolean {
        // 跳过空/无名方法
        if (info.className.isBlank() || info.methodName.isBlank()) return false
        if (isRuntimeDependencyClass(info.className)) return false
        if (isGeneratedSpringProxy(info.className) && classFilters.none { "SpringCGLIB" in it }) return false

        return ClassFilters.include(info.className, classFilters, includeInternal) {
            internalPackagePrefixes.any(info.className::startsWith) ||
                io.vlinx.image.analyzer.core.Hubs.of(analyzer.binaryFile).isPlatformClass(info.className)
        }
    }

    private fun shouldIncludeClass(className: String, includeInternal: Boolean): Boolean {
        if (className.isBlank() || className.startsWith("[")) return false
        if (isRuntimeDependencyClass(className)) return false
        if (isGeneratedSpringProxy(className)) return false
        return ClassFilters.include(className, emptyList(), includeInternal) {
            internalPackagePrefixes.any(className::startsWith) ||
                io.vlinx.image.analyzer.core.Hubs.of(analyzer.binaryFile).isPlatformClass(className)
        }
    }

    private fun isIdentChar(c: Char): Boolean =
        c in 'A'..'Z' || c in 'a'..'z' || c in '0'..'9' || c == '_' || c == '$'

    private fun extractIdentifierTokens(sources: Collection<String>): Set<String> {
        val tokens = HashSet<String>()
        for (source in sources) {
            var i = 0
            val n = source.length
            while (i < n) {
                if (isIdentChar(source[i])) {
                    val start = i
                    while (i < n && isIdentChar(source[i])) i++
                    tokens.add(source.substring(start, i))
                } else {
                    i++
                }
            }
        }
        return tokens
    }

    private fun tokensReferenceType(tokens: Set<String>, sources: Collection<String>, className: String): Boolean {
        val simpleName = io.vlinx.image.analyzer.core.LambdaNames.toJavaIdentifier(className).substringAfterLast('.')
        if (simpleName.isBlank()) return false
        if (simpleName.all(::isIdentChar)) return simpleName in tokens
        return sources.any { sourceReferencesType(it, className) }
    }

    private fun sourceReferencesType(source: String, className: String): Boolean {
        val simpleName = io.vlinx.image.analyzer.core.LambdaNames.toJavaIdentifier(className).substringAfterLast('.')
        if (simpleName.isBlank()) return false
        return Regex("(?<![A-Za-z0-9_$])${Regex.escape(simpleName)}(?![A-Za-z0-9_$])")
            .containsMatchIn(source)
    }

}
