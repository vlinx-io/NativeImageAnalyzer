package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class JavaClassInitializerTest {
    @Test fun initializerUsesJavaBlockSyntaxAndKeepsItsBody() {
        assertEquals("// class: example.Owner\nstatic {\n    System.out.println(\"loaded\");\n}",
            ClassCodeGenerator.initializerDeclaration(
                "// class: example.Owner\nstatic void <clinit>() {\n    System.out.println(\"loaded\");\n}"))
        assertEquals("static {}", ClassCodeGenerator.initializerDeclaration("void <clinit>() {}"))
    }

    @Test fun ordinaryMethodsAndInitializerTextInStringsAreUntouched() {
        val code = "void initialize() {\n    System.out.println(\"void <clinit>() {\");\n}"
        assertEquals(code, ClassCodeGenerator.initializerDeclaration(code))
    }
}
