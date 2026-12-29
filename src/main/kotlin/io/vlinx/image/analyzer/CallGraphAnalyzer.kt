package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.logging.Logger

/**
 * 跨方法数据流分析器 — 构建调用图并推断方法签名信息
 *
 * 在 ProgramAnalyzer 完成首轮分析后运行，从每个方法的 IR0 提取调用信息，
 * 构建全局调用图，并推断返回类型和参数类型。
 */
class CallGraphAnalyzer {

    /**
     * 方法摘要：包含推断出的方法签名和调用关系
     */
    data class MethodSummary(
        val address: Long,
        val className: String,
        val methodName: String,
        var returnType: String? = null,
        val paramTypes: MutableList<String?> = mutableListOf(),
        val callTargets: MutableSet<Long> = mutableSetOf(),
        val callers: MutableSet<Long> = mutableSetOf(),
        var isStatic: Boolean = false,
        var paramCount: Int = 0
    ) {
        val qualifiedName get() = "$className.$methodName"
    }

    /** address → MethodSummary */
    private val summaries = LinkedHashMap<Long, MethodSummary>()

    /** 调用边: caller address → set of callee addresses */
    private val callGraph = LinkedHashMap<Long, MutableSet<Long>>()

    /** 反向边: callee address → set of caller addresses */
    private val reverseCallGraph = LinkedHashMap<Long, MutableSet<Long>>()

    /**
     * 从 ProgramAnalyzer 的分析结果构建调用图和方法摘要
     */
    fun analyze(classResults: List<ProgramAnalyzer.ClassResult>): Map<Long, MethodSummary> {
        // Phase 1: 创建初始摘要并提取调用边
        for (classResult in classResults) {
            for (methodResult in classResult.methods) {
                val result = methodResult.result ?: continue
                val method = result.method
                val info = methodResult.info

                val summary = MethodSummary(
                    address = info.address,
                    className = info.className,
                    methodName = info.methodName
                )

                // 提取调用目标
                for (blockNode in method.getBlockNodes()) {
                    val block = blockNode.value
                    for (insn in block.insns) {
                        if (insn is CallInsn && insn.target > 0) {
                            summary.callTargets.add(insn.target)
                            callGraph.getOrPut(info.address) { mutableSetOf() }.add(insn.target)
                            reverseCallGraph.getOrPut(insn.target) { mutableSetOf() }.add(info.address)
                        }
                    }
                }

                // 推断是否为静态方法（main 方法总是 static；没有 this/rdi 参数的可能是 static）
                summary.isStatic = info.methodName == "main" ||
                        method.parameters.none { it.toString().contains("rdi") || it.toString().contains("x0") }

                // 提取参数数量
                summary.paramCount = method.parameters.size

                summaries[info.address] = summary
            }
        }

        // Phase 2: 填充 callers 集合
        for ((caller, callees) in callGraph) {
            for (callee in callees) {
                summaries[callee]?.callers?.add(caller)
            }
        }

        // Phase 3: 推断返回类型
        inferReturnTypes(classResults)

        // Phase 4: 从调用点推断参数类型
        inferParamTypes(classResults)

        Logger.INFO("Call graph built: ${summaries.size} method summaries, ${callGraph.values.sumOf { it.size }} call edges")

        // 输出统计
        val withReturnType = summaries.values.count { it.returnType != null }
        val withCallers = summaries.values.count { it.callers.isNotEmpty() }
        val withCallees = summaries.values.count { it.callTargets.isNotEmpty() }
        Logger.INFO("  Methods with inferred return type: $withReturnType")
        Logger.INFO("  Methods with callers: $withCallers")
        Logger.INFO("  Methods with callees: $withCallees")

        return summaries
    }

    /**
     * 从方法的生成代码推断返回类型
     *
     * 策略：
     * 1. 分析方法的 Java 代码中 return 语句的值
     * 2. 从 CallInsn.retValue.type 收集在调用点被设置的类型
     */
    private fun inferReturnTypes(classResults: List<ProgramAnalyzer.ClassResult>) {
        for (classResult in classResults) {
            for (methodResult in classResult.methods) {
                val result = methodResult.result ?: continue
                val summary = summaries[methodResult.info.address] ?: continue

                // 从生成的 Java 代码分析 return 语句
                val javaCode = result.javaCode
                val returnType = inferReturnTypeFromCode(javaCode)
                if (returnType != null) {
                    summary.returnType = returnType
                }
            }
        }

        // 第二轮：从调用点的 RetValue.type 推断——如果调用目标是已知方法，
        // 其 RetValue.type 已在 lookupMethodInfoAndApplyResult 中被设置
        for (classResult in classResults) {
            for (methodResult in classResult.methods) {
                val result = methodResult.result ?: continue
                for (blockNode in result.method.getBlockNodes()) {
                    for (insn in blockNode.value.insns) {
                        if (insn is CallInsn && insn.target > 0 && insn.retValue.type.isNotBlank()) {
                            val calleeSummary = summaries[insn.target]
                            if (calleeSummary != null && calleeSummary.returnType == null) {
                                calleeSummary.returnType = insn.retValue.type
                            }
                        }
                    }
                }
            }
        }
    }

    /**
     * 从生成的 Java 代码推断返回类型
     */
    private fun inferReturnTypeFromCode(code: String): String? {
        val lines = code.lines()
        var hasNonVoidReturn = false
        var returnedTypes = mutableSetOf<String>()

        for (line in lines) {
            val trimmed = line.trim()
            if (trimmed.startsWith("return ") && trimmed != "return;" && !trimmed.startsWith("return;")) {
                hasNonVoidReturn = true
                val expr = trimmed.removePrefix("return ").removeSuffix(";").trim()
                val type = inferTypeFromExpression(expr)
                if (type != null) {
                    returnedTypes.add(type)
                }
            }
        }

        if (!hasNonVoidReturn && lines.none { it.trim() == "return;" }) {
            return "void"
        }
        if (!hasNonVoidReturn) {
            return "void"
        }

        // 如果所有 return 推断出同一类型，使用它
        return if (returnedTypes.size == 1) returnedTypes.first() else null
    }

    /**
     * 从表达式推断可能的类型
     */
    private fun inferTypeFromExpression(expr: String): String? {
        return when {
            expr == "true" || expr == "false" -> "boolean"
            expr.matches(Regex("""-?\d+""")) -> "int"
            expr.matches(Regex("""-?\d+L""")) -> "long"
            expr.matches(Regex("""-?\d+\.\d+f""")) -> "float"
            expr.matches(Regex("""-?\d+\.\d+""")) -> "double"
            expr.startsWith("\"") -> "String"
            expr == "null" -> null
            else -> null
        }
    }

    /**
     * 从调用点推断被调用方法的参数类型
     *
     * 策略：在每个调用点，检查传入的实参的类型，传播到被调用方法的对应形参。
     */
    private fun inferParamTypes(classResults: List<ProgramAnalyzer.ClassResult>) {
        // 收集 caller → callee 的参数类型信息
        for (classResult in classResults) {
            for (methodResult in classResult.methods) {
                val result = methodResult.result ?: continue
                for (blockNode in result.method.getBlockNodes()) {
                    for (insn in blockNode.value.insns) {
                        if (insn !is CallInsn || insn.target <= 0) continue
                        val calleeSummary = summaries[insn.target] ?: continue

                        // 从 paramMap 推断类型
                        var paramIndex = 0
                        for ((_, value) in insn.paramMap) {
                            val type = inferTypeFromValue(value)
                            if (type != null) {
                                // 确保 paramTypes 列表足够长
                                while (calleeSummary.paramTypes.size <= paramIndex) {
                                    calleeSummary.paramTypes.add(null)
                                }
                                if (calleeSummary.paramTypes[paramIndex] == null) {
                                    calleeSummary.paramTypes[paramIndex] = type
                                }
                            }
                            paramIndex++
                        }
                    }
                }
            }
        }
    }

    /**
     * 从参数值推断类型
     */
    private fun inferTypeFromValue(value: Any?): String? {
        if (value == null) return null
        val str = value.toString()
        return when {
            str.matches(Regex("""-?\d+""")) && str.toLongOrNull()?.let { it in Int.MIN_VALUE..Int.MAX_VALUE } == true -> "int"
            str.matches(Regex("""-?\d+""")) -> "long"
            str.matches(Regex("""-?\d+\.\d+""")) -> "double"
            str == "true" || str == "false" -> "boolean"
            str.startsWith("\"") -> "String"
            str.startsWith("System.") -> inferTypeFromSystemField(str)
            str.contains("@0x") -> {
                // 堆引用如 "java.io.PrintStream@0x..."
                val className = str.substringBefore("@")
                if (className.contains(".")) className else null
            }
            else -> null
        }
    }

    private fun inferTypeFromSystemField(str: String): String? {
        return when {
            str.startsWith("System.in") -> "java.io.InputStream"
            str.startsWith("System.out") -> "java.io.PrintStream"
            str.startsWith("System.err") -> "java.io.PrintStream"
            else -> null
        }
    }

    fun getSummary(address: Long): MethodSummary? = summaries[address]

    fun getCallers(address: Long): Set<Long> = reverseCallGraph[address] ?: emptySet()

    fun getCallees(address: Long): Set<Long> = callGraph[address] ?: emptySet()

    fun getAllSummaries(): Map<Long, MethodSummary> = summaries
}
