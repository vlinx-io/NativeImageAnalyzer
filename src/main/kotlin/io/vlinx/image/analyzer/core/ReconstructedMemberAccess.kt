package io.vlinx.image.analyzer.core

/** Visibility of synthetic storage and allocation entries required by proved
 * native operations. This is not a claim about original Java modifiers. Resolve
 * field owners at declaration time: later facts can move storage to an ancestor. */
internal class ReconstructedMemberAccess {
    private val fields = linkedSetOf<Triple<String, Long, String>>()
    private val methods = linkedSetOf<Triple<Long, String, String>>()
    private val constructors = linkedSetOf<Triple<String, List<String>, String>>()
    private val allocations = linkedSetOf<Pair<String, String>>()

    fun field(receiver: String, offset: Long, caller: String): Boolean =
        fields.add(Triple(receiver, offset, caller))

    fun method(target: Long, owner: String, caller: String): Boolean = methods.add(Triple(target, owner, caller))

    fun methodModifier(target: Long): String =
        if (methods.any { (address, owner, caller) -> address == target && differentPackage(owner, caller) }) "public " else ""

    // A direct <init> and a native allocation factory can implement the same
    // Java constructor at different addresses. Java access belongs to the
    // owner and parameter signature, while overloads remain independent.
    fun constructor(owner: String, parameters: List<String>, caller: String): Boolean =
        constructors.add(Triple(owner, parameters.toList(), caller))

    fun constructorModifier(owner: String, parameters: List<String>): String =
        if (constructors.any { (type, params, caller) ->
                type == owner && params == parameters && differentPackage(owner, caller)
            }) "public " else ""

    fun allocation(owner: String, caller: String): Boolean = allocations.add(owner to caller)

    fun fieldModifier(owner: String, offset: Long, declaring: (String, Long) -> String?): String =
        if (fields.any { (receiver, off, caller) ->
                off == offset && declaring(receiver, off) == owner && differentPackage(owner, caller)
            }) "public " else ""

    fun allocationModifier(owner: String, subtype: (String, String) -> Boolean): String =
        if (allocations.any { (allocated, caller) ->
                allocated == owner && differentPackage(owner, caller) ||
                    allocated != owner && subtype(allocated, owner) && differentPackage(owner, allocated)
            }) "public " else ""

    private fun differentPackage(a: String, b: String) =
        a.substringBeforeLast('.', "") != b.substringBeforeLast('.', "")
}
