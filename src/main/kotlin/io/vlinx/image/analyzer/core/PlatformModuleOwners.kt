package io.vlinx.image.analyzer.core

/** Module identities come from image Class objects, never from package names. */
internal object PlatformModuleOwners {
    data class Member(val module: Long, val synthetic: Boolean, val platformClass: Boolean)

    fun infer(members: Collection<Member>): Set<Long> = members.filter { it.module > 0 }
        .groupBy { it.module }.filterValues { group ->
            val ordinary = group.filterNot { it.synthetic }
            ordinary.isNotEmpty() && ordinary.all { it.platformClass }
        }.keys
}
