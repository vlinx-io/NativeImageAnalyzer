package io.vlinx.image.analyzer.codegen

/** A public defensive array getter and the bootstrap resource pipeline filling
 * its field. All names/keys below come from the class file, not native offsets. */
internal object PlatformArrayGetter {
    data class Contract(val getter: String, val field: PlatformBytecode.Member, val resourceKey: String,
                        val converter: PlatformBytecode.Member, val initializer: String)
    fun contracts(owner: String): List<Contract> {
        val methods = PlatformBytecode.methods(owner)
        return methods.mapNotNull { method ->
            if (method.access and 1 == 0 || method.access and 8 != 0 || !method.descriptor.startsWith("()[")) return@mapNotNull null
            val code = method.instructions
            if (code.map { it.opcode } != listOf(42, 180, 42, 180, 190, 184, 192, 176)) return@mapNotNull null
            val field = code[1].member ?: return@mapNotNull null
            if (field.owner != owner || field != code[3].member || method.descriptor != "()" + field.descriptor) return@mapNotNull null
            if (code[5].member != PlatformBytecode.Member("java.util.Arrays", "copyOf", "([Ljava/lang/Object;I)[Ljava/lang/Object;")) return@mapNotNull null
            val providers = methods.flatMap { candidate -> candidate.instructions.windowed(4).mapNotNull { slice ->
                val key = slice[0].literal ?: return@mapNotNull null
                if (slice[0].opcode !in setOf(18, 19) || slice[1].opcode != 182 || slice[1].member !=
                    PlatformBytecode.Member("java.util.ResourceBundle", "getStringArray", "(Ljava/lang/String;)[Ljava/lang/String;")) return@mapNotNull null
                val converter = slice[2].member ?: return@mapNotNull null
                if (slice[2].opcode != 184 || converter.descriptor != "(${field.descriptor})${field.descriptor}" ||
                    slice[3].opcode != 181 || slice[3].member != field) return@mapNotNull null
                Triple(key, converter, candidate.name)
            } }.distinct()
            val provider = providers.singleOrNull() ?: return@mapNotNull null
            Contract(method.name, field, provider.first, provider.second, provider.third)
        }
    }
}
