package io.vlinx.image.analyzer.constants

import org.apache.commons.lang3.SystemUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-12
 * @version 1.0.0
 */

object Constants {

    val JAVA_MAIN_WRAPPER_NAME = "IsolateEnterStub__JavaMainWrapper__run"

    val PE_SVM_CODE_SECTION = "__svm_code_section"
    val ELF_SVM_CODE_SECTION = "__svm_code_section"
    val MACHO_SVM_CODE_SECTION = "___svm_code_section"

    val MACHO_ADDR_PREFIX = 4L * 1024 * 1024 * 1024;

    val MAX_MAGIC_LENGTH = 4

    val ELF_MAGIC = byteArrayOf(0x7f, 0x45, 0x4c, 0x46)

    // [VLX-POINT] 由于Byte是有符号数，表示范围是-128到127,而0xcf值为207，超过了Byte的表示范围，0xcf.toByte()即将207转换为Byte表示范围的-49，但其对应的二进制编码仍然为0xcf
    // 获取tobyte也可以理解为将32位的0xcf，截断为有符号的8位的0xcf，根据二进制表示法，有符号的8位0xcf的值即为-49
    val MACHO_MAGIC = byteArrayOf(0xcf.toByte(), 0xfa.toByte(), 0xed.toByte(), 0xfe.toByte())

    val PE_MAGIC = byteArrayOf(0x4d, 0x5a)

    enum class BinType {
        ELF,
        MACHO,
        PE,
        UNKNOWN
    }

    val MACHO_SVM_HEAP_NAME = "__svm_heap"
    val ELF_SVM_HEAP_NAME = ".svm_heap"
    val PE_SVM_HEAP_NAME = ".svm_hea"

    val MACHO_TEXT_SECTION_NAME = "__text"
    val ELF_TEXT_SECTION_NAME = ".text"
    val PE_TEXT_SECTION_NAME = ".text"

    val FIRST_FIELD_OFFSET = 4

    //    val HEAP_OFFSET_LENGTH = 8
    val HEAP_PTR_LENGTH = 4
    val HASH_FIELD_LENGTH = 4
    val ARRAY_LENGTH_LENGTH = 4

    val OBJECT_ALIGNMENT = 8

    val HUB_NAME_PTR_OFFSET = 32
    val STR_VALUE_PTR_OFFSET = 16

    val CLASS_CLASS_NAME = "java.lang.Class"
    val CLASS_STRING = "java.lang.String"

    val DATA_TYPE_UNKNOWN = "unknown"

    val BASIC_DATA_TYPES =
        arrayOf("byte", "short", "int", "long", "float", "double", "char", "boolean")

    val BASIC_DATA_TYPES_32BIT = arrayOf("byte", "short", "int", "char", "boolean")

    val BASIC_DATA_TYPES_FLOAT = arrayOf("float", "double")

    val LOOP_ADDR_PREFIX = 0x6000000

    val METHOD_LOOKUP_DISTANCE_THRESHOLD = 0.30

    val HOME = if (SystemUtils.IS_OS_WINDOWS) {
        "D:/"
    } else {
        System.getProperty("user.home")
    }


}