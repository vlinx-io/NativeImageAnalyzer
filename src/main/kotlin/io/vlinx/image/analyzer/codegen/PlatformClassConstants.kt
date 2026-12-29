package io.vlinx.image.analyzer.codegen

import java.io.ByteArrayInputStream
import java.io.DataInputStream

/** Constants from the actual bootstrap class file. Never load application code
 * or infer a library algorithm from a numeric substring in generated Java.
 */
internal object PlatformClassConstants {
    private data class Facts(val fields: Map<String, Long>, val pool: Map<Int, Long>,
                             val code: Map<Pair<String, String>, ByteArray>)
    private val cache = HashMap<String, Facts?>()

    private fun facts(owner: String): Facts? {
        if (owner !in cache) cache[owner] = try {
            val klass = Class.forName(owner, false, null)
            klass.getResourceAsStream("/" + klass.name.replace('.', '/') + ".class")?.use { read(it.readBytes()) }
        } catch (_: Exception) { null } catch (_: LinkageError) { null }
        return cache[owner]
    }

    fun longField(owner: String, name: String): Long? = facts(owner)?.fields?.get(name)

    /** Restricted long-arithmetic bytecode decoder. Unsupported instructions
     * make the method unknown; operand bytes must never be mistaken for LDC.
     */
    fun longLiterals(owner: String, name: String, descriptor: String): List<Long>? {
        val facts = facts(owner) ?: return null
        val code = facts.code[name to descriptor] ?: return null
        var at = 0
        val values = ArrayList<Long>()
        while (at < code.size) {
            val op = code[at].toInt() and 255
            val width = when (op) {
                0x14, 0xb2, 0xb6, in 0x99..0xa7 -> 3 // ldc2_w, getstatic, invokevirtual, branches
                0x16, 0x37 -> 2 // lload, lstore
                0x00, in 0x1e..0x21, in 0x3f..0x42, 0x69, 0xad -> 1
                else -> return null
            }
            if (at + width > code.size) return null
            if (op == 0x14) {
                val index = ((code[at + 1].toInt() and 255) shl 8) or (code[at + 2].toInt() and 255)
                values.add(facts.pool[index] ?: return null)
            }
            at += width
        }
        return values
    }

    private fun read(bytes: ByteArray): Facts {
        val input = DataInputStream(ByteArrayInputStream(bytes))
        require(input.readInt() == 0xcafebabe.toInt())
        input.skipNBytes(4)
        val utf = arrayOfNulls<String>(input.readUnsignedShort())
        val longs = HashMap<Int, Long>()
        var index = 1
        while (index < utf.size) {
            when (input.readUnsignedByte()) {
                1 -> utf[index] = input.readUTF()
                3, 4, 9, 10, 11, 12, 17, 18 -> input.skipNBytes(4)
                5 -> { longs[index] = input.readLong(); index++ }
                6 -> { input.skipNBytes(8); index++ }
                7, 8, 16, 19, 20 -> input.skipNBytes(2)
                15 -> input.skipNBytes(3)
                else -> error("Unknown constant-pool entry")
            }
            index++
        }
        input.skipNBytes(6)
        input.skipNBytes(input.readUnsignedShort() * 2L)
        fun attributes(consume: (String, ByteArray) -> Unit) {
            repeat(input.readUnsignedShort()) {
                val name = utf[input.readUnsignedShort()].orEmpty()
                val size = input.readInt(); require(size in 0..bytes.size)
                val data = input.readNBytes(size); require(data.size == size)
                consume(name, data)
            }
        }
        val fields = HashMap<String, Long>()
        repeat(input.readUnsignedShort()) {
            val access = input.readUnsignedShort()
            val name = utf[input.readUnsignedShort()].orEmpty()
            val descriptor = utf[input.readUnsignedShort()]
            attributes { attribute, data ->
                if (attribute == "ConstantValue" && descriptor == "J" && access and 0x18 == 0x18 && data.size == 2) {
                    val constant = ((data[0].toInt() and 255) shl 8) or (data[1].toInt() and 255)
                    longs[constant]?.let { fields[name] = it }
                }
            }
        }
        val methods = HashMap<Pair<String, String>, ByteArray>()
        repeat(input.readUnsignedShort()) {
            input.readUnsignedShort()
            val name = utf[input.readUnsignedShort()].orEmpty()
            val descriptor = utf[input.readUnsignedShort()].orEmpty()
            attributes { attribute, data ->
                if (attribute == "Code") {
                    val stream = DataInputStream(ByteArrayInputStream(data))
                    stream.skipNBytes(4)
                    val size = stream.readInt(); require(size in 0..data.size)
                    val code = stream.readNBytes(size); require(code.size == size)
                    methods[name to descriptor] = code
                }
            }
        }
        return Facts(fields, longs, methods)
    }
}
