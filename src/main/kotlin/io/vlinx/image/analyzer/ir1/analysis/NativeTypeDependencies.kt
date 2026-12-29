package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.Expression
import io.vlinx.image.analyzer.ir0.analysis.data.NativeArrayCreation
import io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir0.insn.CmpInsn
import io.vlinx.image.analyzer.ir0.insn.IfInsn

/**
 * Finds class hubs that survived native data-flow analysis even when the
 * corresponding Java class has no independently mapped method.
 *
 * Native Image commonly folds an allocation down to a class-hub constant. The
 * assignment can later become dead after its receiver is reduced to reflective
 * output, but it is still exact evidence that the generated source refers to
 * that type. Keeping this proof at IR0 also avoids guessing dependencies from
 * generated Java identifiers.
 */
internal object NativeTypeDependencies {
    fun discover(methods: Iterable<Method>): Set<String> {
        val classes = linkedSetOf<String>()

        fun visit(value: Any?) {
            when (value) {
                is ClassInstanceInfo -> classes += value.name
                is Expression -> value.items.forEach(::visit)
                is NativeScalarOperation -> value.arguments.forEach(::visit)
                is NativeArrayCreation -> visit(value.length)
                is Map<*, *> -> {
                    value.keys.forEach(::visit)
                    value.values.forEach(::visit)
                }
                is Iterable<*> -> value.forEach(::visit)
                is Array<*> -> value.forEach(::visit)
                is Pair<*, *> -> {
                    visit(value.first)
                    visit(value.second)
                }
            }
        }

        for (method in methods) {
            for (insn in method.getBlockNodes().flatMap { it.value.insns }) {
                when (insn) {
                    is AssignInsn -> {
                        visit(insn.variable)
                        visit(insn.value)
                    }
                    is CallInsn -> {
                        visit(insn.targetInstance)
                        visit(insn.paramMap)
                        visit(insn.multiArrayDimensions)
                    }
                    is IfInsn -> {
                        visit(insn.leftStmt)
                        visit(insn.rightStmt)
                        visit(insn.leftValue)
                        visit(insn.rightValue)
                    }
                    is CmpInsn -> {
                        visit(insn.leftStmt)
                        visit(insn.rightStmt)
                        visit(insn.leftValue)
                        visit(insn.rightValue)
                    }
                }
            }
        }
        return classes
    }
}
