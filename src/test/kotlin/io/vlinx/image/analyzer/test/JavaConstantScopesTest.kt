package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.codegen.JavaConstantScopes
import org.junit.jupiter.api.Test
import kotlin.test.*
class JavaConstantScopesTest {
    @Test fun methodDefinitionCanFeedNestedBranch() {
        assertTrue(JavaConstantScopes.dominates(listOf("void f() {","int x = 9;","if (flag) {","if (x > 1) {","}","}","}"),1,3))
    }
    @Test fun branchDefinitionCannotFeedOtherBranchOrJoin() {
        val code=listOf("void f() {","if (flag) {","int x = 0;","} else {","if (x == 0) {","}","}","if (x == 0) {","}","}")
        assertFalse(JavaConstantScopes.dominates(code,2,4))
        assertFalse(JavaConstantScopes.dominates(code,2,7))
    }
    @Test fun quotedBracesDoNotChangeScopeAndForwardDefinitionsReject() {
        val code=listOf("void f() {","int x = 9;","println(\"} {\");","if (x == 9) {","}","}")
        assertTrue(JavaConstantScopes.dominates(code,1,3))
        assertFalse(JavaConstantScopes.dominates(code,3,1))
    }
}
