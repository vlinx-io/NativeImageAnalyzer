package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformReferenceDelegation
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame

/** Restore only bytecode-proved wrappers whose native constants, caller Class
 * and complete inline invocation chain agree. Cross-class callers require a
 * bridge whose class initialization is checked against the final emitted body. */
internal object InlinedReferenceDelegation {
    fun resolve(binary: BinaryFile, function: SsaFunction, site: CallSite,
                sig: CoreSignature, args: List<Expr>, emittedOwner: String): CorePipeline.ResolvedCall? {
        if (!sig.isStatic || sig.isPublic || sig.descriptor.isEmpty()) return null
        val home = PlatformJdk.homeFor(binary) ?: return null
        val methods = PlatformBytecode.methodsFromJdk(sig.owner, home) ?: return null
        val terminal = PlatformBytecode.Member(sig.owner, sig.name, sig.descriptor)
        val callSize = function.abi.defaultCallInsnSize.toLong()
        val mapping = binary.svmMapping()
        val frames = mapping.getInlineStack(site.address + callSize) ?: return null
        val prefix = frames.takeWhile { it.className == sig.owner }
        if (prefix.isEmpty()) return null
        val apiFrame = prefix.last()
        val root = methods.filter { it.name == apiFrame.methodName && it.access and 9 == 9 &&
            apiFrame.sourceLineNumber in it.sourceLines }.singleOrNull() ?: return null
        val proof = PlatformReferenceDelegation.prove(sig.owner, root, terminal, methods) ?: return null
        if (proof.steps.size != prefix.size || proof.arguments.size != args.size) return null
        for ((step, frame) in proof.steps.reversed().zip(prefix)) {
            if (step.method.owner != frame.className || step.method.name != frame.methodName || step.callOffset != frame.bci) return null
        }
        val caller = frames.getOrNull(prefix.size) ?: return null
        val sensitive = proof.arguments.any { it == PlatformReferenceDelegation.Value.Caller }
        val callerOwner = caller.className.takeIf { sensitive && it != emittedOwner }
        if (callerOwner != null && !Hubs.of(binary).isUser(callerOwner)) return null
        // Reject extra calls inside this exact delegate invocation. A caller's
        // sunk allocation can carry the adapter's areturn BCI; sharing only the
        // outer API frame does not put that allocation inside its invokestatic.
        if (function.blocks.values.any { block -> block.stmts.any { st ->
                if (st !is Stmt.Call || st.site === site) false else {
                    val other = mapping.getInlineStack(st.site.address + callSize).orEmpty()
                    sameDelegationInvocation(other, frames)
                }
            } }) return null
        val hubs = Hubs.of(binary)
        val recovered = recover(proof, PlatformReferenceDelegation.parameters(root.descriptor)?.size ?: return null,
            args, if (sensitive) caller.className else emittedOwner) { actual ->
                HeapAffineValues.of(actual)?.takeIf { it.first == 1L }?.second?.let(hubs::hubAt)?.name
            } ?: return null
        val api = Signatures.fromDescriptor(sig.owner, root.name, root.descriptor, true, true)
        return CorePipeline.ResolvedCall(api, recovered, site, null, callerOwner = callerOwner)
    }

    internal fun sameDelegationInvocation(candidate: List<ResolvedInlineFrame>, expected: List<ResolvedInlineFrame>): Boolean =
        expected.isNotEmpty() && candidate.size >= expected.size &&
            candidate.takeLast(expected.size).zip(expected).all { (a, b) ->
                a.className == b.className && a.methodName == b.methodName && a.bci == b.bci
            }

    fun recover(proof: PlatformReferenceDelegation.Proof, inputCount: Int, args: List<Expr>,
                emittedOwner: String, className: (Expr) -> String?): List<Expr>? {
        if (proof.arguments.size != args.size) return null
        val recovered = arrayOfNulls<Expr>(inputCount)
        for ((value, actual) in proof.arguments.zip(args)) when (value) {
            is PlatformReferenceDelegation.Value.Argument -> {
                val prior = recovered[value.index]
                if (prior != null && !ObjectIdentity.same(prior, actual)) return null
                recovered[value.index] = actual
            }
            // SVM linear pointer compression represents an uncompressed null
            // with the reserved heap-base register (also used by JavaEmitter).
            PlatformReferenceDelegation.Value.Null -> if (HeapAffineValues.of(actual) !in setOf(0L to 0L, 1L to 0L)) return null
            PlatformReferenceDelegation.Value.Caller -> if (className(actual) != emittedOwner) return null
        }
        return recovered.map { it ?: return null }
    }
}
