package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.core.Hubs
import io.vlinx.image.analyzer.core.RuntimeDependencies
import io.vlinx.logging.Logger

/**
 * Spring Boot 应用检测器
 *
 * 检测 native image 是否为 Spring Boot 应用，并自动发现用户代码包。
 *
 * 检测策略：
 * 1. 在 SVM 类名中搜索 Spring Boot 特征类
 * 2. 识别 AOT 生成类（__BeanDefinitions, __ApplicationContextInitializer）
 * 3. 枚举非框架候选类的实际包名（不证明应用/依赖的归属）
 */
class SpringBootDetector(private val binaryFile: BinaryFile) {

    /** Spring Boot 特征类前缀 */
    private val springBootIndicators = listOf(
        "org.springframework.boot.SpringApplication",
        "org.springframework.boot.autoconfigure.",
        "org.springframework.boot.web.",
        "org.springframework.context.annotation."
    )

    /** AOT 生成类的后缀模式 */
    private val aotSuffixes = listOf(
        "__BeanDefinitions",
        "__BeanFactoryRegistrations",
        "__ApplicationContextInitializer",
        "__Autowiring",
        "__ManagementRegistrations"
    )

    /** 框架包前缀（排除） */
    private val frameworkPrefixes = listOf(
        "org.springframework.",
        "org.apache.",
        "com.oracle.svm.",
        "org.graalvm.",
        "jdk.",
        "sun.",
        "java.",
        "javax.",
        "com.fasterxml.",
        "io.netty.",
        "io.micrometer.",
        "org.hibernate.",
        "org.slf4j.",
        "ch.qos.logback.",
        "org.yaml.",
        "jakarta."
    )

    data class DetectionResult(
        val isSpringBoot: Boolean,
        val userPackages: List<String>,
        val aotClasses: List<String>,
        val springVersion: String? = null
    )

    fun detect(): DetectionResult {
        val mappingCount = binaryFile.initSvmMapping()
        if (mappingCount == 0) {
            return DetectionResult(false, emptyList(), emptyList())
        }

        val methodMap = binaryFile.svmMapping().getMappedMethods()
        val hubs = Hubs.of(binaryFile)
        // Inlined/constructor-only business types can have a hub without any
        // independently compiled method. Retain their package too.
        val allClassNames = methodMap.values.map { it.className }.toSet() + hubs.allHubs().map { it.name }

        // Step 1: 检测 Spring Boot 特征
        val hasSpringBoot = allClassNames.any { className ->
            springBootIndicators.any { indicator ->
                className.startsWith(indicator) || className == indicator.removeSuffix(".")
            }
        }

        if (!hasSpringBoot) {
            return DetectionResult(false, emptyList(), emptyList())
        }

        // Step 2: 识别 AOT 生成类
        val aotClasses = allClassNames.filter { className ->
            aotSuffixes.any { suffix -> className.contains(suffix) }
        }.sorted()

        // Step 2b: Root package(s) of the Spring Boot application proved from `*__ApplicationContextInitializer`.
        // Real-world applications (such as Spring PetClinic under `org.springframework.samples.petclinic`)
        // may live inside a framework-like top-level prefix (`org.springframework.*`, `org.apache.*`).
        // Classes under the application's own AOT root package that are NOT owned by a verified runtime JAR
        // are application code and must not be filtered out by `frameworkPrefixes`.
        val appRootPackages = aotClasses
            .filter { it.endsWith("__ApplicationContextInitializer") }
            .map { it.substringBeforeLast('.', "") }
            .filter { it.isNotEmpty() }
            .toSet()

        // Step 3: 从所有非框架且未被依赖 JAR 覆盖的类中推断用户包
        val bootJdkPackages = ModuleLayer.boot().modules().flatMapTo(HashSet<String>()) { it.packages }
        val userClasses = allClassNames.filter { className ->
            val baseClass = io.vlinx.image.analyzer.core.LambdaNames.hostOf(className).substringBefore("\$\$SpringCGLIB\$\$")
            val pkg = baseClass.substringBeforeLast('.', "")
            val inAppRoot = appRootPackages.any { root -> pkg == root || pkg.startsWith("$root.") }
            (inAppRoot || !frameworkPrefixes.any { prefix -> baseClass.startsWith(prefix) }) &&
                    !baseClass.startsWith("com.sun.") &&
                    pkg !in bootJdkPackages &&
                    "\$\$SpringCGLIB\$\$" !in className &&
                    !RuntimeDependencies.contains(binaryFile, className) &&
                    !RuntimeDependencies.contains(binaryFile, baseClass) &&
                    hubs.isUser(baseClass) &&
                    baseClass.contains(".")
        }

        // A single class is still a package member. Frequency and package depth
        // cannot establish ownership or justify dropping a business package.
        val userPackages = ClassFilters.packages(userClasses)

        Logger.DEBUG("Spring Boot detection: ${allClassNames.size} classes, " +
                "${aotClasses.size} AOT classes, ${userClasses.size} user candidates, " +
                "${userPackages.size} user packages")

        return DetectionResult(
            isSpringBoot = true,
            userPackages = userPackages,
            aotClasses = aotClasses
        )
    }

}
