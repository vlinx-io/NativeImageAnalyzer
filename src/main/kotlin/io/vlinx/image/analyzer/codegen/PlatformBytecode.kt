package io.vlinx.image.analyzer.codegen

import java.io.ByteArrayInputStream
import java.io.DataInputStream

/** Bootstrap bytecode is evidence for API contracts, never application source. */
internal object PlatformBytecode {
    data class Member(val owner: String, val name: String, val descriptor: String)
    data class Instruction(val offset: Int, val opcode: Int, val member: Member? = null, val literal: String? = null) {
        var intConstant: Int? = null
        /** Raw IEEE bits, not a host floating-point conversion. */
        var floatBits: Int? = null
        var longConstant: Long? = null
        var classConstant: String? = null
        /** 局部变量读写(xload/xstore 及其 _n 形式)的槽号 */
        var local: Int? = null
        var branchTarget: Int? = null
    }
    data class Method(val name: String, val descriptor: String, val access: Int, val instructions: List<Instruction>) {
        var sourceLines: Set<Int> = emptySet()
        var hasExceptionHandlers: Boolean = false
        var genericSignature: String? = null
        var declaredExceptions: List<String> = emptyList()
    }
    data class Field(val name: String, val descriptor: String, val access: Int)
    data class InnerClass(val inner: String, val outer: String?, val simpleName: String?, val access: Int)
    data class ClassInfo(val signature: String?, val fields: List<Field>, val methods: List<Method>,
                         val access: Int = 0, val innerClasses: List<InnerClass> = emptyList(),
                         val superName: String? = null, val interfaces: List<String> = emptyList())
    private val jdkCache = HashMap<Pair<String, String>, ClassInfo>()
    fun classInfoFromJdk(owner: String, javaHome: String): ClassInfo? = synchronized(jdkCache) {
        jdkCache[owner to javaHome]?.let { return it }
        val bytes = PlatformMethodLines.classBytesFromJdk(owner, javaHome) ?: return null
        readClass(bytes).also { jdkCache[owner to javaHome] = it }
    }
    fun methodsFromJdk(owner: String, javaHome: String): List<Method>? = classInfoFromJdk(owner, javaHome)?.methods
    fun fieldsFromJdk(owner: String, javaHome: String): List<Field>? = classInfoFromJdk(owner, javaHome)?.fields
    private val cache = HashMap<String, List<Method>>()
    fun methods(owner: String): List<Method> = synchronized(cache) { cache.getOrPut(owner) {
        try {
            val klass = Class.forName(owner, false, null)
            klass.getResourceAsStream("/" + owner.replace('.', '/') + ".class")?.use { read(it.readBytes()) }.orEmpty()
        } catch (_: Exception) { emptyList() } catch (_: LinkageError) { emptyList() }
    } }
    fun read(bytes: ByteArray): List<Method> = readClass(bytes).methods

    fun readClass(bytes: ByteArray): ClassInfo {
        val input = DataInputStream(ByteArrayInputStream(bytes))
        require(input.readInt() == 0xcafebabe.toInt())
        input.readUnsignedShort(); input.readUnsignedShort()
        val size = input.readUnsignedShort()
        val tag = IntArray(size); val first = IntArray(size); val second = IntArray(size)
        val longConst = LongArray(size)
        val utf = arrayOfNulls<String>(size)
        var at = 1
        while (at < size) {
            tag[at] = input.readUnsignedByte()
            when (tag[at]) {
                1 -> utf[at] = input.readUTF()
                3, 4 -> first[at] = input.readInt()
                5, 6 -> { longConst[at] = input.readLong(); at++ }
                7, 8, 16, 19, 20 -> first[at] = input.readUnsignedShort()
                9, 10, 11, 12, 17, 18 -> { first[at] = input.readUnsignedShort(); second[at] = input.readUnsignedShort() }
                15 -> { input.readUnsignedByte(); input.readUnsignedShort() }
                else -> error("Unknown constant pool tag")
            }
            at++
        }
        fun member(index: Int): Member {
            require(tag[index] in 9..11 && tag[first[index]] == 7 && tag[second[index]] == 12)
            return Member(utf[first[first[index]]]!!.replace('/', '.'), utf[first[second[index]]]!!, utf[second[second[index]]]!!)
        }
        fun attributes(stream: DataInputStream, consume: (String, ByteArray) -> Unit) {
            repeat(stream.readUnsignedShort()) {
                val name = utf[stream.readUnsignedShort()] ?: error("Missing attribute name")
                val length = stream.readInt(); require(length in 0..bytes.size)
                val data = stream.readNBytes(length); require(data.size == length); consume(name, data)
            }
        }
        val classAccess = input.readUnsignedShort()
        input.readUnsignedShort()
        val superIdx = input.readUnsignedShort()
        val superName = if (superIdx != 0 && superIdx < size && tag[superIdx] == 7) {
            utf[first[superIdx]]?.replace('/', '.')
        } else {
            null
        }
        val ifaceCount = input.readUnsignedShort()
        val interfaces = ArrayList<String>(ifaceCount)
        repeat(ifaceCount) {
            val ifaceIdx = input.readUnsignedShort()
            if (ifaceIdx != 0 && ifaceIdx < size && tag[ifaceIdx] == 7) {
                utf[first[ifaceIdx]]?.replace('/', '.')?.let(interfaces::add)
            }
        }
        val fields = ArrayList<Field>()
        repeat(input.readUnsignedShort()) {
            val access = input.readUnsignedShort()
            val name = utf[input.readUnsignedShort()] ?: error("Missing field name")
            val descriptor = utf[input.readUnsignedShort()] ?: error("Missing field descriptor")
            attributes(input) { _, _ -> }
            fields.add(Field(name, descriptor, access))
        }
        val result = ArrayList<Method>()
        repeat(input.readUnsignedShort()) {
            val access = input.readUnsignedShort(); val name = utf[input.readUnsignedShort()]!!
            val descriptor = utf[input.readUnsignedShort()]!!
            var instructions = emptyList<Instruction>()
            var hasHandlers = false
            val lines = linkedSetOf<Int>()
            var genericSig: String? = null
            var declaredEx: List<String> = emptyList()
            attributes(input) { attribute, data ->
                if (attribute == "Code") {
                    val codeInput = DataInputStream(ByteArrayInputStream(data)); codeInput.skipNBytes(4)
                    val length = codeInput.readInt(); require(length in 0..data.size)
                    val code = codeInput.readNBytes(length); require(code.size == length)
                    instructions = offsets(code).map { offset ->
                        val opcode = code[offset].toInt() and 255
                        fun cp() = if (opcode == 18) code[offset + 1].toInt() and 255
                            else ((code[offset + 1].toInt() and 255) shl 8) or (code[offset + 2].toInt() and 255)
                        val ref = when {
                            opcode in 178..185 -> member(cp())
                            opcode == 186 -> cp().let { indy ->
                                val nat = second[indy]
                                Member("<invokedynamic>", utf[first[nat]]!!, utf[second[nat]]!!)
                            }
                            else -> null
                        }
                        val literal = if (opcode in 18..20 && tag[cp()] == 8) utf[first[cp()]] else null
                        Instruction(offset, opcode, ref, literal).also { i -> i.intConstant = when(opcode) {
                            in 2..8 -> opcode - 3
                            16 -> code[offset + 1].toInt()
                            17 -> (((code[offset + 1].toInt() and 255) shl 8) or (code[offset + 2].toInt() and 255)).toShort().toInt()
                            18, 19 -> if (tag[cp()] == 3) first[cp()] else null
                            else -> null
                        }
                        i.floatBits = when (opcode) {
                            in 11..13 -> (opcode - 11).toFloat().toRawBits()
                            18, 19 -> if (tag[cp()] == 4) first[cp()] else null
                            else -> null
                        }
                        i.longConstant = when (opcode) {
                            9 -> 0L
                            10 -> 1L
                            20 -> if (tag[cp()] == 5) longConst[cp()] else null
                            else -> null
                        }
                        i.classConstant = when (opcode) {
                            18, 19, 187, 189, 192, 193 -> if (tag[cp()] == 7) utf[first[cp()]]?.replace('/', '.') else null
                            else -> null
                        }
                        i.branchTarget = when (opcode) {
                            in 153..168, 198, 199 -> offset + (((code[offset + 1].toInt() and 255) shl 8) or
                                (code[offset + 2].toInt() and 255)).toShort().toInt()
                            200, 201 -> offset + java.nio.ByteBuffer.wrap(code, offset + 1, 4).int
                            else -> null
                        }
                        i.local = when (opcode) {
                            in 21..25, in 54..58 -> code[offset + 1].toInt() and 255
                            in 26..45 -> (opcode - 26) % 4
                            in 59..78 -> (opcode - 59) % 4
                            else -> null
                        } }
                    }
                    val handlerCount = codeInput.readUnsignedShort()
                    hasHandlers = handlerCount != 0
                    codeInput.skipNBytes(handlerCount * 8L)
                    attributes(codeInput) { attribute, data ->
                        if (attribute == "LineNumberTable") {
                            val lineInput = DataInputStream(ByteArrayInputStream(data))
                            repeat(lineInput.readUnsignedShort()) { lineInput.readUnsignedShort(); lines.add(lineInput.readUnsignedShort()) }
                        }
                    }
                } else if (attribute == "Signature" && data.size == 2) {
                    val idx = ((data[0].toInt() and 0xff) shl 8) or (data[1].toInt() and 0xff)
                    genericSig = utf[idx]
                } else if (attribute == "Exceptions" && data.size >= 2) {
                    val exIn = DataInputStream(ByteArrayInputStream(data))
                    val count = exIn.readUnsignedShort()
                    val exList = ArrayList<String>(count)
                    repeat(count) {
                        val cIdx = exIn.readUnsignedShort()
                        if (cIdx in 1 until size && tag[cIdx] == 7) {
                            utf[first[cIdx]]?.replace('/', '.')?.let(exList::add)
                        }
                    }
                    declaredEx = exList
                }
            }
            result.add(Method(name, descriptor, access, instructions).also {
                it.sourceLines = lines; it.hasExceptionHandlers = hasHandlers; it.genericSignature = genericSig
                it.declaredExceptions = declaredEx
            })
        }
        var classSig: String? = null
        val innerClasses = ArrayList<InnerClass>()
        attributes(input) { attribute, data ->
            if (attribute == "Signature" && data.size == 2) {
                val idx = ((data[0].toInt() and 0xff) shl 8) or (data[1].toInt() and 0xff)
                classSig = utf[idx]
            } else if (attribute == "InnerClasses" && data.size >= 2) {
                val ic = DataInputStream(ByteArrayInputStream(data))
                val count = ic.readUnsignedShort()
                if (data.size >= 2 + count * 8) {
                    repeat(count) {
                        val innerIdx = ic.readUnsignedShort()
                        val outerIdx = ic.readUnsignedShort()
                        val nameIdx = ic.readUnsignedShort()
                        val icAccess = ic.readUnsignedShort()
                        val innerName = if (innerIdx != 0 && innerIdx < size && tag[innerIdx] == 7)
                            utf[first[innerIdx]]?.replace('/', '.') else null
                        if (innerName != null) {
                            val outerName = if (outerIdx != 0 && outerIdx < size && tag[outerIdx] == 7)
                                utf[first[outerIdx]]?.replace('/', '.') else null
                            val simpleName = if (nameIdx != 0 && nameIdx < size) utf[nameIdx] else null
                            innerClasses.add(InnerClass(innerName, outerName, simpleName, icAccess))
                        }
                    }
                }
            }
        }
        return ClassInfo(classSig, fields, result, classAccess, innerClasses, superName, interfaces)
    }
    /** Validate boundaries before decoding operands, including variable-length instructions. */
    fun offsets(code: ByteArray): List<Int> {
        fun u(at: Int): Int { require(at in code.indices); return code[at].toInt() and 255 }
        fun word(at: Int): Int = (u(at) shl 24) or (u(at + 1) shl 16) or (u(at + 2) shl 8) or u(at + 3)
        val offsets = ArrayList<Int>(); var at = 0
        while (at < code.size) {
            offsets.add(at)
            val size: Long = when (val op = u(at)) {
                in 0..15, in 26..53, in 59..131, in 133..152, in 172..177, 190, 191, 194, 195 -> 1
                16, 18, in 21..25, in 54..58, 169, 188 -> 2
                17, 19, 20, 132, in 153..168, in 178..184, 187, 189, 192, 193, 198, 199 -> 3
                197 -> 4
                185, 186, 200, 201 -> 5
                196 -> when (u(at + 1)) { 132 -> 6; in 21..25, in 54..58, 169 -> 4; else -> error("Invalid wide instruction") }
                170, 171 -> {
                    val base = (at + 4) and -4
                    val count = if (op == 170) word(base + 8).toLong() - word(base + 4) + 1 else word(base + 4).toLong()
                    require(count >= 0)
                    base.toLong() - at + (if (op == 170) 12 else 8) + count * (if (op == 170) 4 else 8)
                }
                else -> error("Unsupported opcode $op")
            }
            require(size > 0 && size <= code.size.toLong() - at)
            at += size.toInt()
        }
        return offsets
    }
}
