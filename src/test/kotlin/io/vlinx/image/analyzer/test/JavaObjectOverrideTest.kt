package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class JavaObjectOverrideTest {
    @Test fun exactObjectEqualsOverrideHasPublicAccess() {
        assertEquals("public boolean equals(Object other) {\n    return this == other;\n}",
            ClassCodeGenerator.objectOverrideDeclaration("boolean equals(Object other) {\n    return this == other;\n}"))
        assertEquals("    public boolean equals(java.lang.Object value) {}",
            ClassCodeGenerator.objectOverrideDeclaration("    boolean equals(java.lang.Object value) {}"))
    }
    @Test fun overloadsStaticMethodsAndExistingAccessAreUnchanged() {
        for (code in listOf("boolean equals(String value) {}", "static boolean equals(Object value) {}",
                "public boolean equals(Object value) {}", "int equals(Object value) {}")) {
            assertEquals(code, ClassCodeGenerator.objectOverrideDeclaration(code))
        }
    }
    @Test fun bootstrapInterfaceSignaturesRequirePublicAccess() {
        assertEquals("public void run() {}",ClassCodeGenerator.interfaceMethodDeclarations("void run() {}",listOf("java.lang.Runnable")))
        for (code in listOf("int run() {}","void run(int n) {}","static void run() {}")) {
            assertEquals(code,ClassCodeGenerator.interfaceMethodDeclarations(code,listOf("java.lang.Runnable")))
        }
        assertEquals("void run() {}",ClassCodeGenerator.interfaceMethodDeclarations("void run() {}",listOf("MissingApplicationInterface")))
    }
}
