package io.vlinx.image.analyzer


/**
 * 类级代码生成器 - 将同一个类的多个方法聚合为完整的 .java 文件
 *
 * 输入：ProgramAnalyzer.ClassResult（一个类的所有方法分析结果）
 * 输出：完整的 Java 源文件字符串（包含 package、import、class 定义、方法体）
 *
 * @author vlinx <vlinx@vlinx.io>
 */
object ClassCodeGenerator {

    private val AOT_SUFFIXES = listOf(
        "__BeanDefinitions",
        "__BeanFactoryRegistrations",
        "__ApplicationContextInitializer",
        "__Autowiring",
        "__ManagementRegistrations"
    )

    fun generate(
        classResult: ProgramAnalyzer.ClassResult,
        summaries: Map<Long, CallGraphAnalyzer.MethodSummary> = emptyMap()
    ): String {
        val sb = StringBuilder()
        val className = classResult.className
        val successMethods = classResult.methods.filter { it.result != null }
        val binary = io.vlinx.image.analyzer.core.CoreProgram.active
        val binaryModifiers = binary?.let { io.vlinx.image.analyzer.core.Hubs.of(it).modifiers(className) }
        if (binary != null && binaryModifiers != null && (binaryModifiers and 0x2000) != 0 &&
            !io.vlinx.image.analyzer.core.RuntimeDependencies.contains(binary, className)
        ) {
            annotationDeclarationSource(binary, className)?.let { return it }
        }
        annotationDependencySource(className, binaryModifiers)?.let { return it }

        // 提取包名和简单类名（隐藏 Lambda 类的 `$$Lambda/` 在源码与文件名中规范化为 `$$Lambda$`）
        val emittedClassName = io.vlinx.image.analyzer.core.LambdaNames.toJavaIdentifier(className)
        val dotIdx = emittedClassName.lastIndexOf('.')
        val packageName = if (dotIdx >= 0) emittedClassName.substring(0, dotIdx) else ""
        val simpleName = if (dotIdx >= 0) emittedClassName.substring(dotIdx + 1) else emittedClassName

        if (simpleName == "package-info") {
            val pkgSb = StringBuilder()
            binary?.let { b ->
                io.vlinx.image.analyzer.core.EncodedReflectionSignatures.of(b).classAnnotations(className)?.forEach {
                    pkgSb.appendLine(it)
                }
            }
            if (packageName.isNotBlank()) pkgSb.appendLine("package $packageName;")
            return pkgSb.toString()
        }

        // 收集所有方法生成的代码
        val methodCodes = mutableListOf<MethodCode>()
        val allImports = mutableSetOf<String>()
        // A proved initializer attached to main already represents this class's
        // <clinit>. Emitting the independently analyzed entry as well runs its
        // observable effects twice.
        val attachedInitializer = successMethods.any {
            it.result!!.method.classInitializationPrefix.isNotEmpty()
        }

        val enumType = io.vlinx.image.analyzer.core.CoreProgram.kind(className) == "enum"
        val classReflectedMethods = binary?.let {
            io.vlinx.image.analyzer.core.EncodedReflectionSignatures.of(it).declaredMethods(className)
        }.orEmpty()
        val classGenericSig = binary?.let {
            io.vlinx.image.analyzer.core.EncodedReflectionSignatures.of(it).classGenericSignature(className)
        }
        val concreteGenericIfaces = if (classGenericSig != null && !classGenericSig.startsWith("<")) {
            parseClassGenericInterfaces(classGenericSig)
        } else emptyMap()
        val compiledMethodSigs = if (binary != null) successMethods.mapNotNull { m ->
            io.vlinx.image.analyzer.core.Signatures.at(binary, m.info.address)?.let {
                Triple(m.info.methodName, it.params, it.returnType)
            }
        }.toSet() else emptySet()
        for (mr in successMethods) {
            if (mr.info.methodName == "<clinit>" && attachedInitializer) continue
            // 枚举的 values/valueOf/静态初始化与构造由 javac 按声明重新生成
            if (enumType && (mr.info.methodName in setOf("values", "valueOf", "\$values", "<init>") ||
                mr.info.methodName == "<clinit>" && !io.vlinx.image.analyzer.core.CoreProgram.runtimeEnum(className))) continue
            val javaCode = io.vlinx.image.analyzer.ir1.analysis.NativeJniDeclaration.declaration(mr.result!!.method) ?: mr.result!!.javaCode
            // 应用调用图摘要增强方法签名
            var enhancedCode = applyMethodSummary(javaCode, mr.info.address, summaries)
            enhancedCode = instanceFieldAliases(enhancedCode, classResult.fieldAliases)
            val compiledSig = binary?.let { io.vlinx.image.analyzer.core.Signatures.at(it, mr.info.address) }
            val resolvedModifiers = classResult.methodModifiers[mr.info.address] ?: run {
                if (compiledSig != null) {
                    classReflectedMethods.firstOrNull { rm ->
                        rm.name == mr.info.methodName &&
                            (rm.modifiers and 0x1440) == 0 && // non-synthetic, non-bridge, non-abstract
                            rm.params == compiledSig.params
                    }?.modifiers
                } else null
            }
            resolvedModifiers?.let { modifiers ->
                val crossPackage = mr.result!!.fromCore && io.vlinx.image.analyzer.core.CoreProgram.active?.let {
                    io.vlinx.image.analyzer.core.ProgramFacts.of(it).methodAccess(mr.info.address).isNotEmpty()
                } == true
                val access = if (crossPackage) (modifiers and
                    (java.lang.reflect.Modifier.PRIVATE or java.lang.reflect.Modifier.PROTECTED).inv()) or
                    java.lang.reflect.Modifier.PUBLIC else modifiers
                enhancedCode = reflectedMethodAccess(enhancedCode, mr.info.methodName, access)
            }
            // Specialize GraalVM-compiled generic bridge methods (e.g. `PetTypeFormatter.parse(String, Locale): Object`
            // -> `PetTypeFormatter.parse(String, Locale): PetType`, `print(Object, Locale): String` -> `print(PetType, Locale): String`,
            // `ApplicationContextInitializer<GenericApplicationContext>.initialize(ConfigurableApplicationContext)` -> `initialize(GenericApplicationContext)`)
            // when the class implements a binary-proved parameterized interface and the real non-bridge method is proved
            // by `EncodedReflectionSignatures` or interface bytecode generic signatures without its own standalone compiled entry.
            if (concreteGenericIfaces.isNotEmpty() && compiledSig != null && !compiledSig.isStatic && binary != null) {
                val hubs = io.vlinx.image.analyzer.core.Hubs.of(binary)
                val hasBridge = classReflectedMethods.any { rm ->
                    rm.name == mr.info.methodName && (rm.modifiers and 0x0040) != 0 &&
                        rm.params == compiledSig.params && rm.returnType == compiledSig.returnType
                }
                val realFromRefl = if (hasBridge) {
                    classReflectedMethods.filter { rm ->
                        rm.name == mr.info.methodName && (rm.modifiers and 0x1448) == 0 &&
                            rm.params.size == compiledSig.params.size &&
                            rm.params.indices.all { i -> hubs.isSubtype(rm.params[i], compiledSig.params[i]) } &&
                            hubs.isSubtype(rm.returnType, compiledSig.returnType) &&
                            (rm.params != compiledSig.params || rm.returnType != compiledSig.returnType) &&
                            Triple(rm.name, rm.params, rm.returnType) !in compiledMethodSigs
                    }.singleOrNull()?.let { it.params to it.returnType }
                } else null
                val specialized = realFromRefl ?: resolveGenericInterfaceOverride(
                    binary, concreteGenericIfaces, mr.info.methodName, compiledSig, compiledMethodSigs
                )
                if (specialized != null) {
                    enhancedCode = specializeBridgeMethod(
                        enhancedCode, mr.info.methodName, compiledSig.params, compiledSig.returnType,
                        specialized.first, specialized.second
                    )
                }
            }
            enhancedCode = interfaceMethodDeclarations(enhancedCode, classResult.typeInfo?.interfaces.orEmpty())
            // 接口里带方法体的实例方法是默认方法
            if (io.vlinx.image.analyzer.core.CoreProgram.kind(className) == "interface")
                enhancedCode = Regex("(?m)^(\\s*)public (?!static |abstract |default )").replaceFirst(enhancedCode, "$1public default ")
            val parsed = parseMethodCode(if (mr.info.methodName == "<clinit>")
                initializerDeclaration(enhancedCode) else objectOverrideDeclaration(enhancedCode))
            allImports.addAll(parsed.imports)
            methodCodes.add(parsed)
        }

        // 构建 class 定义（含 extends / implements），先处理以收集额外的 import
        val coreKind = io.vlinx.image.analyzer.core.CoreProgram.kind(className)
        val recordComps = if ((coreKind == null || coreKind == "class") && binary != null) {
            io.vlinx.image.analyzer.core.Records.components(binary, className)
        } else null
        if (recordComps != null) allImports.remove("java.lang.Record")
        val classDecl = if (recordComps != null) {
            val compParams = recordComps.joinToString(", ") { comp ->
                val anns = if (comp.annotations.isEmpty()) "" else comp.annotations.joinToString(" ") + " "
                "$anns${comp.sourceType} ${comp.name}"
            }
            StringBuilder("public record $simpleName($compParams)")
        } else {
            StringBuilder("public ${coreKind ?: "class"} $simpleName")
        }
        val typeInfo = classResult.typeInfo
        if (coreKind == "enum" && typeInfo != null) {
            classDecl.append(interfaceInheritance(coreKind, typeInfo.interfaces))
        } else if (coreKind == "interface" && typeInfo != null) {
            val genericIfaces = binary?.let {
                io.vlinx.image.analyzer.core.EncodedReflectionSignatures.of(it).classGenericSignature(className)
            }?.let(::parseClassGenericInterfaces).orEmpty()
            val rendered = typeInfo.interfaces.map { genericIfaces[it] ?: it }
            classDecl.append(interfaceInheritance(coreKind, rendered))
        } else if (typeInfo != null) {
            val superClass = typeInfo.superClassName
            if (recordComps == null && superClass != null && superClass != "java.lang.Object") {
                val superSimple = superClass.substringAfterLast('.')
                classDecl.append(" extends $superSimple")
                val superPkg = if (superClass.contains('.')) superClass.substringBeforeLast('.') else ""
                if (superPkg.isNotBlank() && superPkg != packageName) {
                    allImports.add(superClass)
                }
            }
            if (typeInfo.interfaces.isNotEmpty()) {
                val binary = io.vlinx.image.analyzer.core.CoreProgram.active
                val emittedMethods = if (binary == null) emptyList() else successMethods.mapNotNull { mr ->
                    io.vlinx.image.analyzer.core.Signatures.at(binary, mr.info.address)
                }
                val ifNames = typeInfo.interfaces.map { ifName ->
                    val ifPkg = if (ifName.contains('.')) ifName.substringBeforeLast('.') else ""
                    if (ifPkg.isNotBlank() && ifPkg != packageName) {
                        allImports.add(ifName)
                    }
                    val simpleIf = ifName.substringAfterLast('.')
                    val genericRendered = concreteGenericIfaces[ifName]
                    if (genericRendered != null) {
                        val argsPart = genericRendered.substringAfter('<')
                        "$simpleIf<$argsPart"
                    } else {
                        val typeArgs = binary?.let { parameterizedInterfaceArgs(it, ifName, emittedMethods) }
                        if (typeArgs != null) "$simpleIf<${typeArgs.joinToString(", ")}>" else simpleIf
                    }
                }
                classDecl.append(" implements ${ifNames.joinToString(", ")}")
            }
        }
        if (coreKind != "interface") io.vlinx.image.analyzer.core.CoreProgram.active?.let { binary ->
            val contracts = io.vlinx.image.analyzer.core.ProgramFacts.of(binary).structuralImplementations(className).keys
            if (contracts.isNotEmpty()) classDecl.append(if (" implements " in classDecl) ", " else " implements ")
                .append(contracts.joinToString(", "))
        }
        classDecl.append(" {")

        // 输出 package
        if (packageName.isNotBlank()) {
            sb.appendLine("package $packageName;")
            sb.appendLine()
        }

        // 输出 imports
        if (allImports.isNotEmpty()) {
            for (imp in allImports.sorted()) {
                sb.appendLine("import $imp;")
            }
            sb.appendLine()
        }

        // 输出 class 定义
        // 检查是否为 AOT 生成类
        val isAotGenerated = AOT_SUFFIXES.any { simpleName.contains(it) }
        if (isAotGenerated) {
            sb.appendLine("// [AOT-Generated] Spring Boot AOT compile artifact")
        }
        if (classAnnotationsSupported(binaryModifiers)) binary?.let { binary ->
            io.vlinx.image.analyzer.core.EncodedReflectionSignatures.of(binary).classAnnotations(className)?.forEach {
                sb.appendLine(it)
            }
        }
        sb.appendLine(classDecl.toString())
        sb.appendLine()

        // 新核心还原的静态字段(镜像里没有字段名，按静态字段区里的偏移命名；初值取自镜像堆)
        io.vlinx.image.analyzer.core.StaticFields.declarations[className]?.let { decls ->
            if (decls.isNotEmpty()) {
                sb.appendLine("    // Static fields recovered from the image's static field storage")
                for (d in decls.toSortedMap().values) sb.appendLine("    $d")
                sb.appendLine()
            }
        }

        // 新核心还原的实例成员：字段(镜像里没有字段名，按对象内偏移命名)、抽象方法、无参构造方法
        val hasNoArg = methodCodes.any { mc -> mc.bodyLines.firstOrNull()?.contains(Regex("\\b${Regex.escape(simpleName)}\\(\\)")) == true }
        val coreMembers = io.vlinx.image.analyzer.core.CoreProgram.members(className, simpleName, hasNoArg)
        if (coreMembers.isNotEmpty()) {
            for (m in coreMembers) for (line in m.trimEnd().lines()) sb.appendLine(if (line.isBlank()) "" else "    $line")
            sb.appendLine()
        }

        // 输出推断字段（阶段2基础版）
        if (recordComps == null && classResult.inferredFields.isNotEmpty()) {
            sb.appendLine("    // Inferred fields from this/rdi offset accesses")
            for (f in classResult.inferredFields) {
                sb.appendLine("    // offset=0x${f.offset.toString(16)}, accesses=${f.accessCount}")
                val modifiers = classResult.fieldModifiers[f.offset]?.let(java.lang.reflect.Modifier::toString) ?: "private"
                sb.appendLine("    ${if (modifiers.isEmpty()) "" else "$modifiers "}${f.type} ${f.name};")
            }
            sb.appendLine()
        }

        val emittedReachableFields = if (recordComps != null) {
            classResult.reachableFields.filter { (it.modifiers and java.lang.reflect.Modifier.STATIC) != 0 }
        } else classResult.reachableFields
        if (emittedReachableFields.isNotEmpty()) {
            sb.appendLine("    // Recovered from reachable-field metadata and native instance layout")
            for (field in emittedReachableFields) {
                val modifiers = java.lang.reflect.Modifier.toString(field.modifiers)
                sb.appendLine("    ${if (modifiers.isEmpty()) "" else "$modifiers "}${field.type} ${field.name};")
            }
            sb.appendLine()
        }

        // 输出每个方法
        for ((i, mc) in methodCodes.withIndex()) {
            // 方法体缩进一级
            for (line in mc.bodyLines) {
                if (line.isBlank()) {
                    sb.appendLine()
                } else {
                    sb.append("    ").appendLine(line)
                }
            }
            if (i < methodCodes.size - 1) {
                sb.appendLine()
            }
        }

        // Constructor factories live in coreMembers rather than methodCodes.
        val castHelper = io.vlinx.image.analyzer.core.ImplicitClassCasts
        if (methodCodes.any { mc -> mc.bodyLines.any { it.contains(castHelper.helper + "(") } } ||
            coreMembers.any { it.contains(castHelper.helper + "(") }) {
            sb.appendLine()
            for (line in castHelper.declaration.lines()) sb.appendLine("    $line")
        }

        // 新核心重新抛出受检异常用的辅助方法(泛型擦除后按原样抛出，不改调用方的签名)
        if (methodCodes.any { mc -> mc.bodyLines.any { it.contains("nia\$sneakyThrow(") } }) {
            sb.appendLine()
            sb.appendLine("    @SuppressWarnings(\"unchecked\")")
            sb.appendLine("    private static <T extends Throwable> RuntimeException nia\$sneakyThrow(Throwable t) throws T {")
            sb.appendLine("        throw (T) t;")
            sb.appendLine("    }")
        }

        if (binary != null && io.vlinx.image.analyzer.core.RuntimeDependencies.needsInitializationHelper(binary, className)) {
            sb.appendLine()
            for (line in io.vlinx.image.analyzer.core.RuntimeDependencies.initializerDeclaration.lines()) sb.appendLine("    $line")
        }
        if (binary != null && io.vlinx.image.analyzer.core.RuntimeDependencies.needsClassHelper(binary, className)) {
            sb.appendLine()
            for (line in io.vlinx.image.analyzer.core.RuntimeDependencies.classLookupDeclaration.lines()) sb.appendLine("    $line")
        }

        val fieldHelper = io.vlinx.image.analyzer.core.RuntimeReferenceFields
        if (methodCodes.any { mc -> mc.bodyLines.any { it.contains(fieldHelper.helper + "(") } } ||
            coreMembers.any { it.contains(fieldHelper.helper + "(") }) {
            sb.appendLine()
            for (line in fieldHelper.declaration.lines()) sb.appendLine("    $line")
        }

        if (recordComps == null) for (constructor in classResult.constructors) {
            sb.appendLine()
            val access = java.lang.reflect.Modifier.toString(constructor.modifiers)
            val parameters = constructor.parameters.mapIndexed { index, type -> "$type arg$index" }.joinToString(", ")
            sb.appendLine("    ${if (access.isEmpty()) "" else "$access "}$simpleName($parameters) {")
            for (assignment in constructor.assignments) sb.appendLine("        this.${assignment.field} = arg${assignment.parameter};")
            sb.appendLine("    }")
        }
        sb.appendLine("}")

        return io.vlinx.image.analyzer.core.CoreProgram.enumSource(sb.toString())
    }

    /** Hub names already identify each interface. Keep them qualified: stripping
     * the package both loses cross-package parents and conflates homonyms. */
    internal fun interfaceInheritance(kind: String, interfaces: List<String>): String =
        if (interfaces.isEmpty()) "" else
            (if (kind == "interface") " extends " else " implements ") + interfaces.joinToString(", ")

    /** Parses a JVM class generic signature and maps raw superinterface names to their parameterized Java source spelling. */
    internal fun parseClassGenericInterfaces(classSig: String): Map<String, String> {
        val pos = intArrayOf(0)
        parseFormalTypeParams(classSig, pos)
        readJavaTypeFromJvmSig(classSig, pos) ?: return emptyMap() // skip superclass
        val out = LinkedHashMap<String, String>()
        while (pos[0] < classSig.length) {
            val start = pos[0]
            val rendered = readJavaTypeFromJvmSig(classSig, pos) ?: break
            val raw = rendered.substringBefore('<')
            if ('<' in rendered) out[raw] = rendered
            if (pos[0] == start) break
        }
        return out
    }

    /** Parses a JVM field generic signature (e.g. `Ljava/util/List<L...Pet;>;`) into a Java type string. */
    internal fun parseFieldGenericJavaType(fieldSig: String): String? {
        val pos = intArrayOf(0)
        val t = readJavaTypeFromJvmSig(fieldSig, pos) ?: return null
        return if (pos[0] == fieldSig.length) t else null
    }

    /** Parses a JVM method generic signature into (parameter Java types, return Java type). */
    internal fun parseMethodGenericJavaTypes(methodSig: String): Pair<List<String>, String>? {
        val pos = intArrayOf(0)
        if (pos[0] < methodSig.length && methodSig[pos[0]] == '<') {
            parseFormalTypeParams(methodSig, pos)
        }
        if (pos[0] >= methodSig.length || methodSig[pos[0]] != '(') return null
        pos[0]++
        val params = ArrayList<String>()
        while (pos[0] < methodSig.length && methodSig[pos[0]] != ')') {
            params.add(readJavaTypeFromJvmSig(methodSig, pos) ?: return null)
        }
        if (pos[0] >= methodSig.length || methodSig[pos[0]] != ')') return null
        pos[0]++
        val ret = if (pos[0] < methodSig.length && methodSig[pos[0]] == 'V') {
            pos[0]++
            "void"
        } else {
            readJavaTypeFromJvmSig(methodSig, pos) ?: return null
        }
        return params to ret
    }

    private fun readJavaTypeFromJvmSig(sig: String, pos: IntArray): String? {
        if (pos[0] >= sig.length) return null
        return when (sig[pos[0]]) {
            'Z' -> { pos[0]++; "boolean" }
            'B' -> { pos[0]++; "byte" }
            'C' -> { pos[0]++; "char" }
            'S' -> { pos[0]++; "short" }
            'I' -> { pos[0]++; "int" }
            'J' -> { pos[0]++; "long" }
            'F' -> { pos[0]++; "float" }
            'D' -> { pos[0]++; "double" }
            '[' -> {
                pos[0]++
                val elem = readJavaTypeFromJvmSig(sig, pos) ?: return null
                "$elem[]"
            }
            'T' -> {
                val semi = sig.indexOf(';', pos[0] + 1)
                if (semi < 0) return null
                val tv = sig.substring(pos[0] + 1, semi)
                pos[0] = semi + 1
                tv
            }
            'L' -> {
                pos[0]++
                val sb = StringBuilder()
                while (pos[0] < sig.length) {
                    val ch = sig[pos[0]]
                    when (ch) {
                        ';' -> { pos[0]++; return sb.toString() }
                        '/' -> { sb.append('.'); pos[0]++ }
                        '.' -> { sb.append('.'); pos[0]++ }
                        '<' -> {
                            sb.append('<'); pos[0]++
                            var first = true
                            while (pos[0] < sig.length && sig[pos[0]] != '>') {
                                if (!first) sb.append(", ")
                                first = false
                                when (sig[pos[0]]) {
                                    '*' -> { sb.append('?'); pos[0]++ }
                                    '+' -> { pos[0]++; sb.append("? extends ").append(readJavaTypeFromJvmSig(sig, pos) ?: return null) }
                                    '-' -> { pos[0]++; sb.append("? super ").append(readJavaTypeFromJvmSig(sig, pos) ?: return null) }
                                    else -> sb.append(readJavaTypeFromJvmSig(sig, pos) ?: return null)
                                }
                            }
                            if (pos[0] >= sig.length || sig[pos[0]] != '>') return null
                            sb.append('>'); pos[0]++
                        }
                        else -> { sb.append(ch); pos[0]++ }
                    }
                }
                null
            }
            else -> null
        }
    }

    private fun parameterizedInterfaceArgs(
        binary: io.vlinx.image.analyzer.binfile.BinaryFile,
        ifName: String,
        emittedMethods: List<io.vlinx.image.analyzer.core.CoreSignature>
    ): List<String>? {
        val classSig = io.vlinx.image.analyzer.core.RuntimeDependencies.classSignature(binary, ifName) ?: return null
        val classPos = intArrayOf(0)
        val classTypeParams = parseFormalTypeParams(classSig, classPos)
        if (classTypeParams.isEmpty()) return null
        val ifMethods = io.vlinx.image.analyzer.core.RuntimeDependencies.methods(binary, ifName) ?: return null
        val bindings = Array(classTypeParams.size) { linkedSetOf<String>() }

        for (m in ifMethods) {
            if ((m.access and 0x0400) == 0 || (m.access and 0x0008) != 0) continue // abstract non-static
            val gSig = m.genericSignature ?: continue
            val parsed = parseMethodGenericSig(gSig) ?: continue
            val rawParams = io.vlinx.image.analyzer.core.Signatures.fromDescriptor(
                ifName, m.name, m.descriptor, isStatic = false, isPublic = true
            ).params
            if (rawParams.size != parsed.paramSigs.size) continue

            val candidates = emittedMethods.filter { em ->
                !em.isStatic && em.name == m.name && em.params.size == rawParams.size &&
                    rawParams.indices.all { i ->
                        parsed.paramSigs[i].let { p ->
                            if (p.startsWith("T") && p.endsWith(";")) {
                                io.vlinx.image.analyzer.core.RuntimeDependencyFields.isAssignable(binary, em.params[i], rawParams[i])
                            } else {
                                em.params[i] == rawParams[i] || io.vlinx.image.analyzer.core.RuntimeDependencyFields.isAssignable(binary, em.params[i], rawParams[i])
                            }
                        }
                    }
            }
            val em = candidates.singleOrNull() ?: continue
            for (i in parsed.paramSigs.indices) {
                val pSig = parsed.paramSigs[i]
                if (!pSig.startsWith("T") || !pSig.endsWith(";")) continue
                val tv = pSig.substring(1, pSig.length - 1)
                if (tv in parsed.ownTypeParams) continue
                val idx = classTypeParams.indexOf(tv)
                if (idx < 0) continue
                val actual = em.params[i]
                if (actual == "?" || actual in io.vlinx.image.analyzer.core.ProgramFacts.PRIMITIVE) return null
                bindings[idx].add(actual)
            }
            val rSig = parsed.returnSig
            if (rSig.startsWith("T") && rSig.endsWith(";")) {
                val tv = rSig.substring(1, rSig.length - 1)
                if (tv !in parsed.ownTypeParams) {
                    val idx = classTypeParams.indexOf(tv)
                    if (idx >= 0 && em.returnType != "?" && em.returnType != "void" &&
                        em.returnType !in io.vlinx.image.analyzer.core.ProgramFacts.PRIMITIVE) {
                        bindings[idx].add(em.returnType)
                    }
                }
            }
        }
        val resolved = bindings.map { set -> set.singleOrNull() ?: return null }
        if (resolved.all { it == "java.lang.Object" }) return null
        return resolved
    }

    internal data class ParsedMethodGenericSig(
        val ownTypeParams: Set<String>,
        val paramSigs: List<String>,
        val returnSig: String
    )

    internal fun parseFormalTypeParams(sig: String, pos: IntArray): List<String> {
        if (pos[0] >= sig.length || sig[pos[0]] != '<') return emptyList()
        pos[0]++ // skip '<'
        val params = ArrayList<String>()
        while (pos[0] < sig.length && sig[pos[0]] != '>') {
            val colon = sig.indexOf(':', pos[0])
            if (colon <= pos[0]) return emptyList()
            params.add(sig.substring(pos[0], colon))
            pos[0] = colon
            while (pos[0] < sig.length && sig[pos[0]] == ':') {
                pos[0]++
                if (pos[0] < sig.length && sig[pos[0]] in charArrayOf('L', 'T', '[')) {
                    readFieldTypeSig(sig, pos) ?: return emptyList()
                }
            }
        }
        if (pos[0] >= sig.length || sig[pos[0]] != '>') return emptyList()
        pos[0]++ // skip '>'
        return params
    }

    private fun readFieldTypeSig(sig: String, pos: IntArray): String? {
        if (pos[0] >= sig.length) return null
        val start = pos[0]
        return when (sig[pos[0]]) {
            '[' -> {
                pos[0]++
                if (pos[0] < sig.length && sig[pos[0]] in charArrayOf('B', 'C', 'D', 'F', 'I', 'J', 'S', 'Z')) {
                    pos[0]++
                } else {
                    readFieldTypeSig(sig, pos) ?: return null
                }
                sig.substring(start, pos[0])
            }
            'T' -> {
                val semi = sig.indexOf(';', pos[0] + 1)
                if (semi < 0) return null
                pos[0] = semi + 1
                sig.substring(start, pos[0])
            }
            'L' -> {
                pos[0]++
                var depth = 0
                while (pos[0] < sig.length) {
                    val ch = sig[pos[0]]
                    pos[0]++
                    when (ch) {
                        '<' -> depth++
                        '>' -> if (depth > 0) depth-- else return null
                        ';' -> if (depth == 0) return sig.substring(start, pos[0])
                    }
                }
                null
            }
            else -> null
        }
    }

    internal fun parseMethodGenericSig(sig: String): ParsedMethodGenericSig? {
        val pos = intArrayOf(0)
        val own = if (pos[0] < sig.length && sig[pos[0]] == '<') parseFormalTypeParams(sig, pos).toSet() else emptySet()
        if (pos[0] >= sig.length || sig[pos[0]] != '(') return null
        pos[0]++
        val params = ArrayList<String>()
        while (pos[0] < sig.length && sig[pos[0]] != ')') {
            val ch = sig[pos[0]]
            val p = when (ch) {
                'B', 'C', 'D', 'F', 'I', 'J', 'S', 'Z' -> { pos[0]++; ch.toString() }
                'L', 'T', '[' -> readFieldTypeSig(sig, pos) ?: return null
                else -> return null
            }
            params.add(p)
        }
        if (pos[0] >= sig.length || sig[pos[0]] != ')') return null
        pos[0]++
        if (pos[0] >= sig.length) return null
        val ret = if (sig[pos[0]] == 'V' || sig[pos[0]] in charArrayOf('B', 'C', 'D', 'F', 'I', 'J', 'S', 'Z')) {
            val ch = sig[pos[0]]; pos[0]++; ch.toString()
        } else {
            readFieldTypeSig(sig, pos) ?: return null
        }
        return ParsedMethodGenericSig(own, params, ret)
    }

    /** JVM class initializers have no Java method name or return type. */
    internal fun initializerDeclaration(code: String): String =
        Regex("""(?m)^(\s*)(?:(?:public|private|protected|static|final)\s+)*void\s+<clinit>\(\)\s*\{""")
            .replace(code) { "${it.groupValues[1]}static {" }

    /** An emitted instance override cannot weaken Object's public access. */
    internal fun objectOverrideDeclaration(code: String): String =
        Regex("""(?m)^([ \t]*)boolean[ \t]+equals[ \t]*\([ \t]*(?:java\.lang\.)?Object[ \t]+[\w$]+[ \t]*\)[ \t]*\{""")
            .replace(code) { "${it.groupValues[1]}public ${it.value.trimStart()}" }

    internal fun instanceFieldAliases(code: String, aliases: Map<String, String>): String {
        if (aliases.isEmpty()) return code
        val masked = io.vlinx.image.analyzer.codegen.JavaQuotedText.mask(code)
        val names = aliases.keys.joinToString("|") { Regex.escape(it) }
        // The semantic equals emitter owns both receiver identifiers. Restrict
        // replacement to their members; literals and unrelated locals survive.
        val text = Regex("\\b(this|otherValue)\\.($names)\\b").replace(masked.text) {
            it.groupValues[1] + "." + aliases.getValue(it.groupValues[2])
        }
        return masked.restore(text)
    }

    internal fun reflectedMethodAccess(code: String, name: String, modifiers: Int): String {
        val access = java.lang.reflect.Modifier.toString(modifiers and 7)
        return Regex("(?m)^([ \\t]*)(?:(?:public|private|protected)[ \\t]+)?([\\w.$\\[\\]]+[ \\t]+${Regex.escape(name)}\\(\\))")
            .replace(code) { it.groupValues[1] + (if (access.isEmpty()) "" else "$access ") + it.groupValues[2] }
    }

    internal fun specializeBridgeMethod(
        code: String,
        name: String,
        erasedParams: List<String>,
        erasedRet: String,
        realParams: List<String>,
        realRet: String
    ): String {
        val headerRe = Regex("(?m)^([ \\t]*(?:(?:public|private|protected)[ \\t]+)?)(${Regex.escape(erasedRet)})([ \\t]+${Regex.escape(name)}\\()([^)]*)(\\))")
        val headerMatch = headerRe.find(code)
        var out = if (headerMatch != null) {
            val rawArgs = headerMatch.groupValues[4].trim()
            val argParts = if (rawArgs.isEmpty()) emptyList() else rawArgs.split(",").map { it.trim() }
            if (argParts.size == realParams.size) {
                val newArgs = argParts.mapIndexed { idx, part ->
                    val eType = erasedParams[idx]
                    val rType = realParams[idx]
                    if (eType != rType && part.contains(eType)) part.replaceFirst(eType, rType) else part
                }.joinToString(", ")
                val rep = "${headerMatch.groupValues[1]}$realRet${headerMatch.groupValues[3]}$newArgs${headerMatch.groupValues[5]}"
                code.replaceRange(headerMatch.range, rep)
            } else code
        } else code
        if (realRet != erasedRet && realRet != "void") {
            out = Regex("(?m)^([ \\t]*return[ \\t]+)([^;]+)(;)")
                .replace(out) { m ->
                    val expr = m.groupValues[2].trim()
                    if (expr == "null") m.value else "${m.groupValues[1]}(($realRet) ($expr))${m.groupValues[3]}"
                }
        }
        return out
    }

    private fun resolveGenericInterfaceOverride(
        binary: io.vlinx.image.analyzer.binfile.BinaryFile,
        concreteGenericIfaces: Map<String, String>,
        methodName: String,
        compiledSig: io.vlinx.image.analyzer.core.CoreSignature,
        compiledMethodSigs: Set<Triple<String, List<String>, String>>
    ): Pair<List<String>, String>? {
        val hubs = io.vlinx.image.analyzer.core.Hubs.of(binary)
        val home = io.vlinx.image.analyzer.core.PlatformJdk.homeFor(binary)
        val matches = LinkedHashSet<Pair<List<String>, String>>()
        for ((iface, rendered) in concreteGenericIfaces) {
            val lt = rendered.indexOf('<')
            val gt = rendered.lastIndexOf('>')
            if (lt < 0 || gt <= lt) continue
            val concreteArgs = splitTopLevelTypeArgs(rendered.substring(lt + 1, gt))
            val ifaceSig = io.vlinx.image.analyzer.core.RuntimeDependencies.classSignature(binary, iface)
                ?: home?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.classInfoFromJdk(iface, it)?.signature }
                ?: continue
            val typeVarNames = parseFormalTypeParamNames(ifaceSig)
            if (typeVarNames.size != concreteArgs.size || typeVarNames.isEmpty()) continue
            val subst = typeVarNames.zip(concreteArgs).toMap()
            val methods = io.vlinx.image.analyzer.core.RuntimeDependencies.methods(binary, iface)
                ?: home?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk(iface, it) }
                ?: continue
            for (m in methods) {
                if (m.name != methodName || (m.access and 0x0008) != 0) continue
                val gsig = m.genericSignature ?: continue
                val (gp, gret) = parseMethodGenericJavaTypes(gsig) ?: continue
                if (gp.size != compiledSig.params.size) continue
                val (erasedP, erasedR) = io.vlinx.image.analyzer.core.RuntimeDependencyFields.parseMethodDescriptor(m.descriptor) ?: continue
                if (erasedP != compiledSig.params || erasedR != compiledSig.returnType) continue
                val realP = gp.map { t -> (subst[t] ?: t).substringBefore('<') }
                val realR = (subst[gret] ?: gret).substringBefore('<')
                if (realP == compiledSig.params && realR == compiledSig.returnType) continue
                if (realP.indices.all { i -> hubs.isSubtype(realP[i], compiledSig.params[i]) } &&
                    hubs.isSubtype(realR, compiledSig.returnType) &&
                    Triple(methodName, realP, realR) !in compiledMethodSigs
                ) {
                    matches.add(realP to realR)
                }
            }
        }
        return matches.singleOrNull()
    }

    private fun parseFormalTypeParamNames(sig: String): List<String> {
        if (!sig.startsWith("<")) return emptyList()
        val names = ArrayList<String>()
        var i = 1
        var depth = 0
        while (i < sig.length) {
            if (depth == 0 && sig[i] == '>') break
            if (depth == 0) {
                val colon = sig.indexOf(':', i)
                if (colon <= i) break
                names.add(sig.substring(i, colon))
                i = colon + 1
                // Skip class bound and interface bounds (each starts with ':' or type sig)
                while (i < sig.length) {
                    val c = sig[i]
                    if (c == '<') { depth++; i++ }
                    else if (c == '>') {
                        if (depth == 0) break
                        depth--; i++
                    } else if (depth == 0 && c == ';') {
                        i++
                        if (i < sig.length && sig[i] == ':') { i++; continue }
                        break
                    } else if (depth == 0 && c == ':') {
                        i++
                    } else {
                        i++
                    }
                }
            } else {
                if (sig[i] == '<') depth++ else if (sig[i] == '>') depth--
                i++
            }
        }
        return names
    }

    private fun splitTopLevelTypeArgs(s: String): List<String> {
        val out = ArrayList<String>()
        var depth = 0
        var start = 0
        for (i in s.indices) {
            when (s[i]) {
                '<' -> depth++
                '>' -> depth--
                ',' -> if (depth == 0) {
                    out.add(s.substring(start, i).trim())
                    start = i + 1
                }
            }
        }
        if (start < s.length) out.add(s.substring(start).trim())
        return out
    }

    /** A native class's bootstrap interfaces supply an independent public
     * access contract. Match the emitted signature, not the method name alone. */
    internal fun interfaceMethodDeclarations(code: String, interfaces: List<String>): String {
        var result = code
        for (name in interfaces) {
            val type = runCatching { Class.forName(name, false, null) }.getOrNull()?.takeIf { it.isInterface } ?: continue
            for (method in type.methods.filter { it.parameterCount == 0 && !java.lang.reflect.Modifier.isStatic(it.modifiers) }) {
                val returns = setOfNotNull(method.returnType.canonicalName, method.returnType.simpleName)
                    .joinToString("|") { Regex.escape(it) }
                result = Regex("(?m)^([ \\t]*)(?:(?:public|private|protected)[ \\t]+)?((?:$returns)[ \\t]+${Regex.escape(method.name)}\\(\\))")
                    .replace(result) { it.groupValues[1] + "public " + it.groupValues[2] }
            }
        }
        return result
    }

    /**
     * 从单方法的 JavaCodeGenerator 输出中提取 imports 和方法体
     */
    private fun parseMethodCode(javaCode: String): MethodCode {
        val lines = javaCode.lines()
        val imports = mutableSetOf<String>()
        val bodyLines = mutableListOf<String>()
        var inImports = true

        for (line in lines) {
            val trimmed = line.trim()
            if (inImports) {
                when {
                    trimmed.startsWith("import ") && trimmed.endsWith(";") -> {
                        val importPath = trimmed.removePrefix("import ").removeSuffix(";").trim()
                        imports.add(importPath)
                        continue
                    }
                    trimmed.isEmpty() && bodyLines.isEmpty() -> continue  // 跳过 import 和方法体之间的空行
                    else -> inImports = false
                }
            }
            if (!inImports) {
                bodyLines.add(line)
            }
        }

        // 去掉尾部空行
        while (bodyLines.isNotEmpty() && bodyLines.last().isBlank()) {
            bodyLines.removeAt(bodyLines.size - 1)
        }

        return MethodCode(imports, bodyLines)
    }

    private data class MethodCode(
        val imports: Set<String>,
        val bodyLines: List<String>
    )

    /** Emits a complete `@interface` source declaration when binary reflection metadata
     * proves meta-annotations, completeness of declared elements, and every element default.
     * Returns null (failing closed to [annotationDependencySource]) on any unproved contract. */
    private fun annotationDeclarationSource(
        binary: io.vlinx.image.analyzer.binfile.BinaryFile,
        className: String
    ): String? {
        val dotIdx = className.lastIndexOf('.')
        val packageName = if (dotIdx >= 0) className.substring(0, dotIdx) else ""
        val simpleName = if (dotIdx >= 0) className.substring(dotIdx + 1) else className
        if ('$' in simpleName || !javax.lang.model.SourceVersion.isIdentifier(simpleName) ||
            javax.lang.model.SourceVersion.isKeyword(simpleName)
        ) return null
        val decl = io.vlinx.image.analyzer.core.EncodedReflectionSignatures.of(binary).annotationDeclaration(className)
            ?: return null
        val out = StringBuilder()
        if (packageName.isNotBlank()) {
            out.appendLine("package $packageName;")
            out.appendLine()
        }
        for (ann in decl.metaAnnotations) out.appendLine(ann)
        val access = if ((decl.modifiers and java.lang.reflect.Modifier.PUBLIC) != 0) "public " else ""
        out.appendLine("${access}@interface $simpleName {")
        for (el in decl.elements) {
            for (ann in el.annotations) out.appendLine("    $ann")
            val def = if (el.defaultValue != null) " default ${el.defaultValue}" else ""
            out.appendLine("    ${el.returnType} ${el.name}()$def;")
        }
        out.appendLine("}")
        return out.toString()
    }

    /** An empty ordinary interface is not an annotation declaration: it loses
     * elements, defaults and meta-annotations and shadows a real dependency.
     * Until that contract is reconstructed, leave it explicitly external. */
    internal fun annotationDependencySource(name: String, modifiers: Int?): String? =
        if (modifiers != null && modifiers and 0x2000 != 0)
            "// [Unrestored annotation declaration] $name\n" +
                "// Requires the original annotation definition, including elements, defaults and meta-annotations.\n"
        else null

    /** A class annotation belongs to the declared type even when all its
     * methods were inlined. Synthetic classes and interface/annotation
     * skeletons still require separate declaration contracts. */
    internal fun classAnnotationsSupported(modifiers: Int?): Boolean =
        modifiers != null && modifiers and (0x1000 or 0x0200 or 0x2000) == 0

    /**
     * 应用调用图摘要增强方法代码
     *
     * 1. 如果摘要有推断的返回类型，替换方法签名中的 "void"
     * 2. 如果摘要有推断的参数类型，增强参数声明
     */
    private fun applyMethodSummary(
        javaCode: String,
        address: Long,
        summaries: Map<Long, CallGraphAnalyzer.MethodSummary>
    ): String {
        val summary = summaries[address] ?: return javaCode
        val lines = javaCode.lines().toMutableList()

        // 查找方法签名行（第一个包含方法名+括号的非注释行）
        for (i in lines.indices) {
            val line = lines[i].trim()
            // 跳过注释和空行
            if (line.startsWith("//") || line.startsWith("import ") || line.isBlank()) continue
            // 跳过 "public static void main" — 不需要修改
            if (line.contains("public static void main")) break

            // 匹配方法签名模式: [returnType] methodName(params)
            val sigPattern = Regex("""^(void|int|long|double|float|boolean|String|Object|var)\s+(\w+)\s*\(([^)]*)\)""")
            val match = sigPattern.find(line) ?: continue

            val currentRetType = match.groupValues[1]
            val methodName = match.groupValues[2]
            val currentParams = match.groupValues[3]

            var modified = false
            var newRetType = currentRetType
            var newParams = currentParams

            // 替换返回类型（从 void → 推断的类型，仅当方法确实有非void return）
            if (currentRetType == "void" && summary.returnType != null && summary.returnType != "void") {
                newRetType = summary.returnType!!
                modified = true
            }

            // 增强参数类型
            if (currentParams.isNotBlank() && summary.paramTypes.isNotEmpty()) {
                val params = currentParams.split(",").map { it.trim() }
                val enhanced = params.mapIndexed { idx, param ->
                    if (idx < summary.paramTypes.size && summary.paramTypes[idx] != null) {
                        val inferredType = summary.paramTypes[idx]!!
                        // 如果参数没有类型注释（只是 var 或 sp_0 之类的名字），添加类型
                        if (!param.contains(" ")) {
                            "${inferredType.substringAfterLast('.')} $param"
                        } else {
                            param
                        }
                    } else {
                        param
                    }
                }
                val newParamsStr = enhanced.joinToString(", ")
                if (newParamsStr != currentParams) {
                    newParams = newParamsStr
                    modified = true
                }
            }

            if (modified) {
                val newSig = "$newRetType $methodName($newParams)"
                lines[i] = lines[i].replace(match.value, newSig)
            }
            break
        }

        return lines.joinToString("\n")
    }
}
