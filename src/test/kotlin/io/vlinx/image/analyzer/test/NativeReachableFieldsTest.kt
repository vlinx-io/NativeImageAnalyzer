package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeReachableFields
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeReachableFieldsTest {
    @Test fun allocatedAndConstantClassReceiversBothRetainReflectionEvidence() {
        assertTrue(NativeReachableFields.observesRuntimeClass("Child c = new Child(); c.getClass().getFields();", "Child"))
        assertTrue(NativeReachableFields.observesRuntimeClass("Child.class.getFields();", "Child"))
        assertTrue(NativeReachableFields.observesRuntimeClass("p.Child.class.getDeclaredFields();", "p.Child"))
        assertTrue(NativeReachableFields.observesRuntimeClass("p.Child . class . getFields ( );", "p.Child"))
    }

    @Test fun textNamesUnrelatedClassesAndNonReflectionUsesDoNotCount() {
        for (source in listOf("\"Child.class.getFields();\"", "// Child.class.getFields();", "/* new Child(); */",
                "OtherChild.class.getFields();", "p.Child.class.getFields();", "Child.class.getMethods();", "consume(Child.class);"))
            assertFalse(NativeReachableFields.observesRuntimeClass(source, "Child"), source)
    }
}
