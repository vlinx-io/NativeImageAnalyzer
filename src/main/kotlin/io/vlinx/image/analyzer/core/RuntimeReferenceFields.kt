package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.ir1.analysis.NativeHeapGetter

/** A native reference slot is not a JVM field offset. Bind it through an
 * independently mapped pure getter in the matching JDK, then read the named
 * field directly. Calling the getter would introduce virtual dispatch, including
 * arbitrary overrides absent from the original native field load. */
internal object RuntimeReferenceFields {
    data class Field(val owner: String, val name: String, val type: String)
    private data class Key(val receiver: String, val offset: Long, val width: Int)
    private val cache = java.util.WeakHashMap<BinaryFile, MutableMap<Key, Field?>>()

    fun pureGetter(owner: String, method: PlatformBytecode.Method): Field? {
        if (method.access and (8 or 0x20 or 0x400) != 0 || method.hasExceptionHandlers ||
            !method.descriptor.startsWith("()") || method.instructions.size != 3) return null
        val (receiver, load, result) = method.instructions
        if (receiver.opcode != 42 || load.opcode != 180 || result.opcode != 176) return null
        val field = load.member ?: return null
        if (field.owner != owner || field.descriptor.firstOrNull() !in setOf('L', '[') ||
            method.descriptor != "()${field.descriptor}") return null
        return Field(owner, field.name, io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(field.descriptor))
    }

    fun field(binary: BinaryFile, receiver: String, offset: Long, width: Int): Field? {
        if (!RuntimeDependencies.contains(binary, receiver) || width != 4 || offset < 4) return null
        val key = Key(receiver, offset, width)
        val entries = synchronized(cache) { cache.getOrPut(binary) { hashMapOf() } }
        synchronized(entries) {
            if (entries.containsKey(key)) return entries[key]
            return discover(binary, receiver, offset, width).also { entries[key] = it }
        }
    }

    private fun discover(binary: BinaryFile, receiver: String, offset: Long, width: Int): Field? {
        val home = PlatformJdk.homeFor(binary) ?: return null
        val hubs = Hubs.of(binary)
        val candidates = linkedSetOf<Field>()
        for (owner in hubs.superChain(receiver)) {
            // External implementation names alone do not prove their layout.
            // Start with matching-platform ancestors; other fields stay unknown.
            val methods = PlatformBytecode.methodsFromJdk(owner, home) ?: continue
            if (hubs.modifiers(owner)?.and(1) != 1) continue
            if (hubs.fixedFieldsSize(owner)?.let { offset + width <= it } != true) continue
            for (method in methods) {
                if (methods.count { it.name == method.name } != 1) continue
                val bound = pureGetter(owner, method) ?: continue
                val component = bound.type.replace("[]", "")
                if (component !in ProgramFacts.PRIMITIVE && hubs.modifiers(component)?.and(1) != 1) continue
                val native = NativeHeapGetter.field(binary, owner, method.name, true) ?: continue
                if (native.offset == offset && native.bytes == width) candidates.add(bound)
            }
        }
        return candidates.singleOrNull()
    }

    const val helper = "nia\$readRuntimeReference"
    fun call(binary: BinaryFile, caller: String, field: Field, receiver: String): String {
        if (binary.svmMapping().methodsOf(caller, helper).isNotEmpty())
            throw CorePipeline.Unsupported("runtime field helper conflicts with a mapped method")
        // JVM field names cannot contain these Java-literal delimiters in the
        // matched platform declarations. Reject instead of producing bad code.
        if (field.name.any { it == '"' || it == '\\' || it.code < 32 })
            throw CorePipeline.Unsupported("unsupported runtime field name")
        return "$helper($receiver, ${field.owner}.class, \"${field.name}\", ${field.type}.class)"
    }

    /** Recompute the JVM offset from the exact declaring Field. Never pass a
     * native address/offset to Unsafe. All receiver/type/static/null checks happen
     * first; direct reads preserve hiding, overrides and volatile access semantics.
     * This external-runtime bridge requires the standard JDK jdk.unsupported
     * module, and does not require opening the declaring platform package. */
    val declaration = """
        private static java.lang.Object $helper(java.lang.Object receiver, java.lang.Class<?> owner,
                java.lang.String name, java.lang.Class<?> type) {
            java.util.Objects.requireNonNull(receiver);
            if (!owner.isInstance(receiver)) throw new java.lang.IllegalArgumentException("runtime field receiver");
            try {
                java.lang.reflect.Field field = owner.getDeclaredField(name);
                if (java.lang.reflect.Modifier.isStatic(field.getModifiers()) || type.isPrimitive() || field.getType() != type)
                    throw new java.lang.LinkageError("runtime field contract changed");
                java.lang.reflect.Field access = sun.misc.Unsafe.class.getDeclaredField("theUnsafe");
                access.setAccessible(true);
                sun.misc.Unsafe memory = (sun.misc.Unsafe) access.get(null);
                long offset = memory.objectFieldOffset(field);
                return java.lang.reflect.Modifier.isVolatile(field.getModifiers())
                    ? memory.getObjectVolatile(receiver, offset) : memory.getObject(receiver, offset);
            } catch (java.lang.ReflectiveOperationException failure) {
                throw new java.lang.LinkageError("runtime field binding failed", failure);
            }
        }
    """.trimIndent()
}
