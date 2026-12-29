package io.vlinx.image.analyzer.meta

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.util.LEByteUtils
import io.vlinx.logging.Logger


/**
 * NativeImage 元数据解析器
 *
 * 尝试从二进制文件的特定段（如 __svm_methoddata、__svm_codeinfo）中
 * 解析出方法的名称、签名等元信息。当前实现基于 radare2 的符号表和函数列表，
 * 后续可扩展为直接解析 NativeImage 内嵌的 CodeInfoTable。
 *
 * GraalVM NativeImage 在编译时会在二进制文件中嵌入方法元数据：
 * - ELF: .svm_methoddata, .svm_codeinfo sections
 * - MachO: __svm_methoddata, __svm_codeinfo sections
 * - PE: .svmmethod, .svmcinfo sections
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class NativeImageMetadata(private val binaryFile: BinaryFile) {

    /**
     * 方法元数据信息
     */
    data class MethodInfo(
        val addr: Long,
        val name: String,
        val className: String = "",
        val signature: String = "",
        val returnType: String = "",
        val paramTypes: List<String> = emptyList(),
        val isStatic: Boolean = false
    ) {
        /**
         * 获取简短方法名（不含包名）
         */
        fun shortName(): String {
            val dotIndex = name.lastIndexOf('.')
            return if (dotIndex >= 0) name.substring(dotIndex + 1) else name
        }

        /**
         * 获取类的简短名称
         */
        fun shortClassName(): String {
            val dotIndex = className.lastIndexOf('.')
            return if (dotIndex >= 0) className.substring(dotIndex + 1) else className
        }
    }

    private val methodMap = LinkedHashMap<Long, MethodInfo>()

    // SVM内部方法名前缀 -> 映射到Java标准库
    private val svmInternalMap = mapOf(
        "com.oracle.svm.core.jdk." to "",
        "com.oracle.svm.core." to "",
    )

    /**
     * 解析元数据
     */
    fun parse() {
        // 策略1: 从已有的 metaMethods (radare2解析结果) 中提取
        parseFromR2Symbols()
    }

    /**
     * 从radare2的符号/函数分析结果中提取方法信息
     * radare2在aac之后会识别出函数，我们利用这些信息作为元数据源
     */
    private fun parseFromR2Symbols() {
        // BinaryFile在初始化时已经通过r2 aac分析了二进制，
        // getMethod()时会通过 analyzeMethodWithR2 获取函数边界
        // 这里我们直接使用已知的方法信息
        // 实际的方法信息会在 getMethod() 调用时按需解析
    }

    /**
     * 获取已解析的方法数量
     */
    fun getMethodCount(): Int {
        return methodMap.size
    }

    /**
     * 通过地址获取方法信息
     */
    fun getMethodInfo(addr: Long): MethodInfo? {
        return methodMap[addr]
    }

    /**
     * 添加方法信息（可由外部分析器在分析过程中动态添加）
     */
    fun addMethodInfo(info: MethodInfo) {
        methodMap[info.addr] = info
    }

    /**
     * 尝试从方法的全限定名中解析出类名和方法名
     * 例如: "com.example.Main.main(java.lang.String[])" -> className="com.example.Main", name="main"
     */
    fun parseMethodName(fullName: String): MethodInfo? {
        if (fullName.isBlank() || fullName.startsWith("sub_") || fullName.startsWith("fcn.")) {
            return null
        }

        // 去掉参数部分
        val parenIndex = fullName.indexOf('(')
        val nameWithoutParams = if (parenIndex >= 0) fullName.substring(0, parenIndex) else fullName
        val paramsPart = if (parenIndex >= 0) fullName.substring(parenIndex) else ""

        // 分离类名和方法名
        val dotIndex = nameWithoutParams.lastIndexOf('.')
        if (dotIndex < 0) return null

        val className = nameWithoutParams.substring(0, dotIndex)
        val methodName = nameWithoutParams.substring(dotIndex + 1)

        // 解析参数类型
        val paramTypes = if (paramsPart.isNotBlank()) {
            paramsPart.removeSurrounding("(", ")")
                .split(",")
                .map { it.trim() }
                .filter { it.isNotBlank() }
        } else {
            emptyList()
        }

        return MethodInfo(
            addr = 0,
            name = methodName,
            className = className,
            signature = fullName,
            paramTypes = paramTypes
        )
    }

    /**
     * 判断是否为NativeImage/SVM内部方法
     */
    fun isSvmInternalMethod(name: String): Boolean {
        return name.startsWith("com.oracle.svm.") ||
                name.startsWith("org.graalvm.")
    }

    /**
     * 判断是否为ImplicitExceptions类的方法（边界检查等）
     */
    fun isImplicitException(name: String): Boolean {
        return name.contains("ImplicitExceptions") ||
                name.contains("ExceptionUnwind")
    }

    /**
     * 判断是否为TLAB分配方法
     */
    fun isTlabAllocation(name: String): Boolean {
        return name.contains("ThreadLocalAllocation.slowPathNew")
    }

    /**
     * 判断是否为Safepoint检查
     */
    fun isSafepointCheck(name: String): Boolean {
        return name.contains("Safepoint.enterSlowPath")
    }

    /**
     * 获取所有已解析的方法信息
     */
    fun getAllMethods(): Collection<MethodInfo> {
        return methodMap.values
    }
}
