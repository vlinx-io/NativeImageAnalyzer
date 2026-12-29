package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode as B

internal object PlatformConstructionTemplates {
    private val cache = java.util.WeakHashMap<BinaryFile, MutableMap<String, PrivateConstructionGraphs.Graph?>>()

    fun get(binary: BinaryFile, owner: String,
            build: (Long, CoreSignature) -> PrivateConstructionGraphs.Graph?): PrivateConstructionGraphs.Graph? = synchronized(cache) {
        val records = cache.getOrPut(binary) { hashMapOf() }
        if (records.containsKey(owner)) return records[owner]
        val stub = PlatformConstructorFactories.noArgumentNameFor(binary, owner) ?: return null
        val entry = binary.svmMapping().getMappedMethods().values.singleOrNull {
            it.className == "com.oracle.svm.core.code.FactoryMethodHolder" && it.methodName == stub
        } ?: run { records[owner] = null; return null }
        val home = PlatformJdk.homeFor(binary) ?: return null
        val methodsLookup: (String) -> List<B.Method>? = { cls ->
            RuntimeDependencies.methods(binary, cls) ?: B.methodsFromJdk(cls, home)
        }
        val fieldsLookup: (String) -> List<B.Field>? = { cls ->
            RuntimeDependencies.fields(binary, cls) ?: B.fieldsFromJdk(cls, home)
        }
        val isRuntimeDep = RuntimeDependencies.contains(binary, owner)
        val rawSignature = PlatformConstructorFactories.signature(binary, entry.address, stub)
            ?.takeIf { it.owner == owner }
            ?: if (isRuntimeDep) {
                RuntimeDependencies.methods(binary, owner).orEmpty()
                    .singleOrNull { it.name == "<init>" && it.descriptor == "()V" && (it.access and 0x0001) != 0 && (it.access and 0x0408) == 0 }
                    ?.let { Signatures.fromDescriptor(owner, "<init>", "()V", isStatic = true, isPublic = true).copy(returnType = owner) }
            } else null
        if (rawSignature == null) { records[owner] = null; return null }

        var replacementFactory: CoreSignature? = null
        if (isRuntimeDep) {
            val publicClass = RuntimeDependencies.isPublicClass(binary, owner)
            if (!rawSignature.isPublic || !publicClass) {
                replacementFactory = findPublicZeroArgFactory(binary, owner) ?: run { records[owner] = null; return null }
            }
        } else if (!rawSignature.isPublic) {
            records[owner] = null
            return null
        }

        if (!PlatformConstructionPurity.prove(owner, methodsLookup, fieldsLookup)) {
            records[owner] = null
            return null
        }
        val graph = try {
            build(entry.address, rawSignature)?.copy(factory = replacementFactory)
        } catch (_: CorePipeline.Unsupported) { null }
        records[owner] = graph
        graph
    }

    /** Proves a public static zero-argument factory in the same package that exclusively returns `new owner()`. */
    private fun findPublicZeroArgFactory(binary: BinaryFile, targetOwner: String): CoreSignature? {
        val pkg = targetOwner.substringBeforeLast('.', "")
        val matches = ArrayList<CoreSignature>()
        for (candidateCls in RuntimeDependencies.classesInPackage(binary, pkg)) {
            if (!RuntimeDependencies.isPublicClass(binary, candidateCls)) continue
            for (m in RuntimeDependencies.methods(binary, candidateCls).orEmpty()) {
                if ((m.access and 0x0009) != 0x0009 || (m.access and 0x0400) != 0 || m.hasExceptionHandlers) continue
                if (!m.descriptor.startsWith("()L") || !m.descriptor.endsWith(";")) continue
                val ins = m.instructions
                if (ins.size != 4) continue
                if (ins[0].opcode != 187 || ins[1].opcode != 89 || ins[2].opcode != 183 || ins[3].opcode != 176) continue
                val ctor = ins[2].member ?: continue
                if (ctor.owner != targetOwner || ctor.name != "<init>" || ctor.descriptor != "()V") continue
                val sig = Signatures.fromDescriptor(candidateCls, m.name, m.descriptor, isStatic = true, isPublic = true)
                if (sig.params.isEmpty() && sig.returnType != "void") matches.add(sig)
            }
        }
        return matches.singleOrNull()
    }
}
