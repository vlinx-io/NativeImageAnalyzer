package io.vlinx.image.analyzer.binfile

import capstone.Capstone
import com.github.katjahahn.parser.PELoader
import com.github.katjahahn.parser.optheader.StandardFieldEntryKey
import com.github.katjahahn.parser.optheader.WindowsEntryKey
import com.github.katjahahn.parser.sections.SectionLoader
import com.github.katjahahn.parser.sections.SectionCharacteristic
import com.github.katjahahn.parser.sections.edata.ExportNameEntry
import com.google.common.collect.HashBasedTable
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.Messages
import io.vlinx.image.analyzer.ir0.analysis.AnalysisOptions
import io.vlinx.image.analyzer.ir0.analysis.ICodeAnalyzer
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.meta.MetaMethod
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.image.analyzer.radare2.R2Pipe
import io.vlinx.image.analyzer.util.ExceptionUtils
import io.vlinx.image.analyzer.util.LEByteUtils
import io.vlinx.logging.Logger
import org.eclipse.cdt.utils.elf.ElfHelper
import org.eclipse.cdt.utils.elf.Elf.PHdr
import org.eclipse.cdt.utils.macho.MachO64.SegmentCommand
import org.eclipse.cdt.utils.macho.MachOHelper64
import java.io.File
import java.io.RandomAccessFile
import java.nio.channels.FileChannel
import kotlin.math.min


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-12
 * @version 1.0.0
 */

/**
 * 镜像堆里某个数组的某个元素。
 *
 * @param instance     数组对象本身
 * @param className    数组的类型描述符，如 `[I`
 * @param length       数组长度
 * @param index        目标地址落在第几个元素
 * @param elementWidth 单个元素占几个字节
 */
data class ArrayElementRef(
    val instance: InstanceInfo,
    val className: String,
    val length: Int,
    val index: Long,
    val elementWidth: Int
) {
    /**
     * 元素是不是基本类型。
     *
     * 只有基本类型数组的内容能从镜像堆里如实读出来、写成初始化表达式。
     * 引用数组的元素是压缩指针，指向别的对象，光有下标说明不了任何事情，
     * 声明也只能凭空写一个 `new T[n]` —— 那是在说程序分配了这个数组，
     * 而它其实是编译期就摆在堆里的。
     */
    val primitive: Boolean
        get() = className.length == 2 && className[0] == '[' && className[1] in "ZBCSIFJD"
}

abstract class BinaryFile(val filePath: String) {

    companion object {
        /** 往回找数组对象头的最大距离(字节)。超过就当查不到，不猜。 */
        private const val MAX_ARRAY_HEADER_SEARCH_BACK = 0x20000L

        /** 数组长度的合理上限，超过说明读到的不是长度字段。 */
        private const val MAX_ARRAY_LENGTH = 1 shl 24

        /** 用来推导消息字段偏移的方法。它的方法体就是"读 this 的某个偏移再返回"。 */
        private const val THROWABLE_GET_MESSAGE = "java.lang.Throwable.getMessage"

        /** 反汇编它开头多少字节就够了 —— 方法体很短。 */
        private const val THROWABLE_GET_MESSAGE_SCAN_BYTES = 64

        /** 对象头之后第一个字段的偏移。 */
        private const val FIRST_FIELD = 4L

        /** 扫字段最多扫到这里。再往后就可能读到紧挨着的下一个对象身上了。 */
        private const val MAX_SCANNED_FIELD = 32L

        private const val STDOUT_FD = 1
        private const val STDERR_FD = 2
    }


    private val raf = RandomAccessFile(filePath, "r")
    private val heap = Heap()
    private val classNameCache = HashMap<Long, String?>()

    private var r2pipeInstance: R2Pipe? = null
    private fun getR2pipe(): R2Pipe = r2pipeInstance ?: R2Pipe(filePath).also { r2pipeInstance = it }
    protected val metaMethods = mutableMapOf<Long, MetaMethod>()

    var mainAddr: Long = 0
    var svmHeapAddr: Long = 0
    var svmHeapSize: Long = 0
    var svmCodeSection: Long = 0
    var peImageBase: Long = 0
    private var javaMainAddr: Long = 0
    private var heapBaseOffset: Long = 0  // 自动探测，替代硬编码的 0x80000
    private var detectedHubNamePtrOffset: Int = Constants.HUB_NAME_PTR_OFFSET

    var binType = Constants.BinType.UNKNOWN
    val methods = LinkedHashMap<Long, Method>()

    var fileSize = 0L

    val METHOD_BUFFER_CACHE_SIZE = 10240

    var built = false

    private var memory = ByteArray(0)
    private var memorySize = 0
    private val readOnlyRegions = ReadOnlyRegions()

    fun isReadOnlyMemory(address: Long, width: Int): Boolean {
        val normalized = if (binType == Constants.BinType.MACHO && address >= Constants.MACHO_ADDR_PREFIX) {
            address - Constants.MACHO_ADDR_PREFIX
        } else address
        return readOnlyRegions.contains(normalized, width)
    }

    private val classInstances = HashBasedTable.create<String, Int, ClassInstanceInfo>()

    // SVM 方法映射（从堆元数据中解析方法名）
    private val svmMethodMapping: SVMMethodMapping by lazy { SVMMethodMapping(this) }
    private var svmMappingInitialized = false

    /**
     * 获取堆基址偏移量（供 SVM 组件使用）
     */
    fun getHeapBaseOffset(): Long = heapBaseOffset

    /**
     * 获取镜像堆在 isolate 地址空间中的结束偏移（`heapBaseOffset + svmHeapSize`）。
     * `.svm_heap` 在压缩引用坐标下占据 `[heapBaseOffset, heapBaseOffset + svmHeapSize)`。
     */
    fun getHeapEndOffset(): Long = heapBaseOffset + svmHeapSize

    /**
     * 获取已加载内存的大小（供 SVM 组件使用）
     */
    fun getMemorySize(): Long = memorySize.toLong()

    init {
        this.raf.use {
            val buffer = ByteArray(Constants.MAX_MAGIC_LENGTH)
            synchronized(this.raf) {
                raf.read(buffer)
            }

            if (buffer.contentEquals(Constants.ELF_MAGIC)) {
                this.binType = Constants.BinType.ELF
            } else if (buffer.contentEquals(Constants.MACHO_MAGIC)) {
                this.binType = Constants.BinType.MACHO
            } else {
                // pe header length = 2
                val header = buffer.copyOf(2)
                if (header.contentEquals(Constants.PE_MAGIC)) {
                    this.binType = Constants.BinType.PE
                }
            }

            if (this.binType == Constants.BinType.UNKNOWN) {
                throw Exception("Unsupported binary file type")
            }

            this.fileSize = raf.length()
            // 获取svmCodeSection, svmHeapAddr, svmHeapSize, mainAddr
            parseBinFile()
        }

        // 自动探测堆基址偏移量（必须在 parseBinFile 之后，memory 已加载）
        this.heapBaseOffset = detectHeapBaseOffset()
    }

    private fun updateMethodMethods() {
        // 获取方法列表信息
        val result = getR2pipe().cmd("aflt")
        val lines = result.lines()

        for (line in lines) {
            val metaMethod = createMethaMethod(line) ?: continue
            metaMethods[metaMethod.addr] = metaMethod
        }
    }

    private fun createMethaMethod(line: String): MetaMethod? {
        if (!line.startsWith("0x")) {
            return null
        }

        val strs = line.split(" ")
        val items = mutableListOf<String>()
        for (str in strs) {
            if (str.trim().isBlank()) {
                continue
            }
            items.add(str)
        }

        val addr = items[0].drop(2).toLong(16)
        if (methods[addr] != null) {
            return null
        }
        val size = items[2].toInt()
        val name = items[3]
        return MetaMethod(addr, size, name)
    }

    private fun parseBinFile() {
        when (binType) {
            Constants.BinType.ELF -> {
                parseElf()
            }

            Constants.BinType.MACHO -> {
                parseMacho()
            }

            Constants.BinType.PE -> {
                parsePe()
            }

            else -> {
                throw Exception("Unsupported binary file type")
            }
        }
    }

    private fun parsePe() {
        val peData = PELoader.loadPE(File(filePath))
        this.peImageBase = runCatching { peData.optionalHeader.get(WindowsEntryKey.IMAGE_BASE) }.getOrDefault(0L)
        val sections = peData.sectionTable.sectionHeaders
        sections.find { it.name == Constants.PE_SVM_HEAP_NAME || it.name == Constants.ELF_SVM_HEAP_NAME }?.let {
            this.svmHeapAddr = it.alignedVirtualAddress
            this.svmHeapSize = maxOf(it.alignedSizeOfRaw, it.alignedVirtualSize)
        }

        var fallbackMainRva = 0L
        runCatching { SectionLoader(peData).loadExportSection() }.getOrNull()?.exportEntries?.forEach { entry ->
            if (entry is ExportNameEntry) {
                if (entry.name().startsWith(Constants.JAVA_MAIN_WRAPPER_NAME)) {
                    this.mainAddr = entry.symbolRVA()
                } else if (entry.name() == Constants.PE_SVM_CODE_SECTION) {
                    this.svmCodeSection = entry.symbolRVA()
                } else if (entry.name() == "main") {
                    fallbackMainRva = entry.symbolRVA()
                }
            }
        }
        if (this.svmCodeSection == 0L) {
            sections.find { it.name == Constants.PE_TEXT_SECTION_NAME }?.let {
                this.svmCodeSection = it.alignedVirtualAddress
                Logger.DEBUG("svmCodeSection derived from .text section: 0x${this.svmCodeSection.toString(16)}")
            }
        }
        if (this.mainAddr == 0L) {
            this.mainAddr = if (fallbackMainRva != 0L) fallbackMainRva
                else runCatching { peData.optionalHeader.get(StandardFieldEntryKey.ADDR_OF_ENTRY_POINT) }.getOrDefault(0L)
        }

        sections.sortedBy { it.alignedPointerToRaw }.forEach {
            val rawSize = minOf(it.alignedSizeOfRaw, maxOf(0L, this.fileSize - it.alignedPointerToRaw))
            val virtualSpan = maxOf(rawSize, it.alignedVirtualSize)
            if (rawSize > 0L) {
                fillMemory(it.alignedVirtualAddress, it.alignedPointerToRaw, rawSize)
            }
            if (virtualSpan > rawSize) {
                ensureMemoryCapacity(it.alignedVirtualAddress + virtualSpan)
            }
            if (virtualSpan > 0L) {
                readOnlyRegions.add(it.alignedVirtualAddress, virtualSpan,
                    SectionCharacteristic.IMAGE_SCN_MEM_READ in it.characteristics &&
                        SectionCharacteristic.IMAGE_SCN_MEM_WRITE !in it.characteristics)
            }
        }
    }

    private fun parseMacho() {
        val machOHelper64 = MachOHelper64(filePath)
        machOHelper64.machO.loadBinary()
        this.mainAddr = machOHelper64.machO.entry

        run svmCodeSection@{
            machOHelper64.machO.symbols.forEach { symbol ->
                if (symbol.toString() == Constants.MACHO_SVM_CODE_SECTION) {
                    this.svmCodeSection = symbol.n_value - Constants.MACHO_ADDR_PREFIX
                    return@svmCodeSection
                }
            }
            // 如果找不到 ___svm_code_section 符号（如 stripped 二进制），
            // 从 __text section 的 addr 推导出代码起始地址
            machOHelper64.machO.sections.find { it.sectname.startsWith("__text") && it.segment.segname.startsWith("__TEXT") }?.let {
                this.svmCodeSection = it.addr - Constants.MACHO_ADDR_PREFIX
                Logger.DEBUG("svmCodeSection derived from __text section: 0x${this.svmCodeSection.toString(16)}")
            }
        }

        machOHelper64.machO.sections.find { it.sectname.startsWith(Constants.MACHO_SVM_HEAP_NAME) }?.let {
            this.svmHeapAddr = it.addr - 4L * 1024 * 1024 * 1024
            this.svmHeapSize = it.size
        }

        val segments = HashSet<SegmentCommand>()
        machOHelper64.machO.sections.forEach { segments.add(it.segment) }
        segments.sortedBy { it.fileoff }.forEach {
            fillMemory(it.vmaddr - Constants.MACHO_ADDR_PREFIX, it.fileoff, it.filesize)
            readOnlyRegions.add(it.vmaddr - Constants.MACHO_ADDR_PREFIX, it.filesize,
                it.initprot and SegmentCommand.VM_PROT_READ != 0 && it.initprot and SegmentCommand.VM_PROT_WRITE == 0)
        }
    }


    private fun parseElf() {
        val PT_LOAD = 1
        val elfHelper = ElfHelper(filePath)
        elfHelper.use {
            val baseAddress = elfHelper.elf.pHdrs[0].p_paddr.value.toLong() - elfHelper.elf.pHdrs[0].p_offset
            val section = elfHelper.elf.getSectionByName(Constants.ELF_SVM_HEAP_NAME)
            this.svmHeapAddr = section.sh_addr.value.toLong()
            this.svmHeapSize = section.sh_size
            elfHelper.localFunctions.find { it.toString().startsWith(Constants.JAVA_MAIN_WRAPPER_NAME) }
                ?.let { this.mainAddr = it.st_value.value.toLong() - baseAddress }

            elfHelper.elf.pHdrs.forEach { hdr ->
                if (hdr.p_type.toInt() != PT_LOAD) {
                    return@forEach
                }
                fillMemory(hdr.p_vaddr.value.toLong() - baseAddress, hdr.p_offset, hdr.p_filesz)
                readOnlyRegions.add(hdr.p_vaddr.value.toLong() - baseAddress, hdr.p_filesz,
                    hdr.p_flags.toInt() and PHdr.PF_R != 0 && hdr.p_flags.toInt() and PHdr.PF_W == 0)
            }

            run svmCodeSection@{
                elfHelper.elf.symbols.forEach { symbol ->
                    if (symbol.toString() == Constants.ELF_SVM_CODE_SECTION) {
                        // TODO 验证下不使用pie编译的情况
                        this.svmCodeSection = symbol.st_value.value.toLong()
                        return@svmCodeSection
                    }
                }
            }
        }
    }

    private fun ensureMemoryCapacity(neededLong: Long) {
        val needed = neededLong.toInt()
        if (needed > memory.size) {
            var newCap = if (memory.isEmpty()) 1 shl 20 else memory.size
            while (newCap < needed) {
                newCap = maxOf(needed, newCap + (newCap ushr 1))
            }
            memory = memory.copyOf(newCap)
        }
        if (needed > memorySize) memorySize = needed
    }

    private fun fillMemory(vmAddr: Long, offset: Long, size: Long) {
        val map = synchronized(this.raf) {
            raf.channel.map(
                FileChannel.MapMode.READ_ONLY,
                offset,
                size
            )
        }

        val dst = vmAddr.toInt()
        val len = size.toInt()
        ensureMemoryCapacity(vmAddr + size)
        map.get(memory, dst, len)
    }

    fun findJavaMainAddr(): Long {
        if (this.javaMainAddr != 0L) {
            return this.javaMainAddr
        }

        // mainAddr 是原始偏移量，R2 需要虚拟地址
        val entryAddr = when (this.binType) {
            Constants.BinType.MACHO -> this.mainAddr + Constants.MACHO_ADDR_PREFIX
            else -> this.mainAddr
        }

        val mainMethod = getMethod(entryAddr)
        mainMethod!!.analyze()

        var nextMainAddr = 0L

        run main@{
            mainMethod.getBlockNodes().forEach { blockNode ->
                val insn = blockNode.value.insns.filterIsInstance<CallInsn>().first()
                nextMainAddr = insn.target
                return@main
            }
        }

        val nextMainMethod = getMethod(nextMainAddr)
        nextMainMethod!!.analyze()
        var runCore0Addr = 0L
        run runCore0@{
            nextMainMethod!!.getBlockNodes().forEach { blockNode ->
                blockNode.value.insns.filterIsInstance<CallInsn>().forEach {
                    if (it.brief().contains("runCore0")) {
                        runCore0Addr = it.target
                        return@runCore0
                    }
                }
            }
        }

        val runCore0Method = getMethod(runCore0Addr)
        runCore0Method!!.analyze()
        var javaMainAddr = 0L
        run javaMain@{
            runCore0Method!!.getBlockNodes().forEach { blockNode ->
                blockNode.value.insns.filterIsInstance<CallInsn>().forEach {
                    if (it.brief().contains("com.oracle.svm.core.JavaMainWrapper\$JavaMainSupport")) {
                        javaMainAddr = it.target
                        return@javaMain
                    }
                }
            }
        }

        if (javaMainAddr == 0L) {
            throw Exception("Can't find JavaMainAddr")
        }

        return javaMainAddr
    }

    abstract fun getArch(): String

    /** Exact bytes at a heap-relative data address; unlike an encoded object
     * reference, a byte-array element address has no removable flag bits. */
    fun readHeapBytes(offset: Long, length: Int): ByteArray {
        require(offset >= 0 && length >= 0 && offset <= getHeapEndOffset() - length)
        return readMemory(getHeapObjectAddr(offset), length)
    }

    fun readByteFromHeap(offset: Long): Byte {
        val addr = getHeapObjectAddr(removeFlags(offset))
        var buffer = readMemory(addr, 1)
        return buffer[0]
    }

    fun readShortFromHeap(offset: Long): Short {
        val addr = getHeapObjectAddr(removeFlags(offset))
        var buffer = readMemory(addr, 2)
        return LEByteUtils.toShort(buffer)
    }

    fun readIntFromHeap(offset: Long): Int {
        val addr = getHeapObjectAddr(removeFlags(offset))
        var buffer = readMemory(addr, 4)
        return LEByteUtils.toInt(buffer)
    }

    fun readLongFromHeap(offset: Long): Long {
        val addr = getHeapObjectAddr(removeFlags(offset))
        var buffer = readMemory(addr, 8)
        return LEByteUtils.toLong(buffer)
    }

    fun readFloatFromHeap(offset: Long): Float {
        val addr = getHeapObjectAddr(removeFlags(offset))
        var buffer = readMemory(addr, 4)
        return LEByteUtils.toFloat(buffer)
    }

    fun readDoubleFromHeap(offset: Long): Double {
        val addr = getHeapObjectAddr(removeFlags(offset))
        var buffer = readMemory(addr, 8)
        return LEByteUtils.toDouble(buffer)
    }

    fun getInstanceFromHeap(offset: Int): HeapDataInfo? {
        var hubOffset = offset.toLong()
        hubOffset = hubOffset.shl(3)
        return getInstanceFromHeap(hubOffset)
    }

    fun getInstanceFromHeap(offset: Long): HeapDataInfo? {
        // Core analysis probes constants speculatively. Decoded coordinates below
        // the image heap base cannot identify an object; do not read code bytes or
        // construct an exception for every repeated probe of the same small value.
        if (offset < heapBaseOffset) return null
        try {
            if (offset > getHeapEndOffset()) {
                throw AnalyzerException(Messages.SVM_HEAP_OVERFLOW)
            }

            this.heap.getObject(offset)?.let { return it }

            // offset转换成在文件中的实际地地址
            val addr = getHeapObjectAddr(offset)

            // instance的头8位即为hubOffset, hub即这个对象所属的class
            // 2024.3.12 instance的头4位即为hubOffset, hub即这个对象所属的class
            var buffer = readMemory(addr, Constants.HEAP_PTR_LENGTH)

            // 参考vlinx-notes/源码研究/graalvm/动态调试.md 了解这里的算法
            var hubOffset = LEByteUtils.toInt(buffer).toLong()
            hubOffset = hubOffset.shr(5)
            hubOffset = hubOffset.shl(3)

            if (hubOffset == 0L) {
                return null
            }

            if (hubOffset > getHeapEndOffset()) {
                return null
            }

            val className = getClassName(hubOffset)
            if (className.isNullOrBlank()) {
                throw AnalyzerException(Messages.CAN_NOT_GET_CLASSNAME_FROM_HEAP)
            }

            if (className == Constants.CLASS_CLASS_NAME) {
                val name = getClassName(removeFlags(offset))
                return addInstanceToHeap(ClassInstanceInfo(offset, hubOffset, name))
            } else if (className == Constants.CLASS_STRING) {
                val value = getStringOfString(offset)
                return addInstanceToHeap(StringInstanceInfo(offset, hubOffset, className, value))
            } else {
                return addInstanceToHeap(InstanceInfo(offset, hubOffset, className))
            }

            return null
        } catch (t: Throwable) {
            Logger.ERROR(
                "Get instance[0x${offset.toString(16)}] from heap error: " + ExceptionUtils.getExceptionInfo(
                    t
                )
            )
            return null
        }
    }

    private fun addInstanceToHeap(instance: InstanceInfo): HeapDataInfo {
        val heapDataInfo = HeapDataInfo(instance.offset, HeapDataInfo.Type.REFERENCE, instance)
        if (instance is ClassInstanceInfo) {
            this.classInstances.put(instance.name, instance.index, instance)
        }

        this.heap.addObject(instance.offset, heapDataInfo)
        return heapDataInfo
    }

    private fun getStringOfString(offset: Long, maximumBytes: Int = Int.MAX_VALUE): String =
        NativeHeapString.read(offset, heapBaseOffset, svmHeapSize, maximumBytes) { at, length ->
            readMemory(getHeapObjectAddr(at), length)
        } ?: throw AnalyzerException(Messages.SVM_HEAP_OVERFLOW)

    /**
     * 尝试从堆中的 byte[] 对象读取其内容作为字符串
     * 用于从字符串拼接中间 buffer 还原原始前缀
     *
     * @param byteArrayOffset byte[] 对象在 .svm_heap 中的偏移
     * @return UTF-8 字符串内容，解析失败返回 null
     */
    fun resolveStringFromByteArray(byteArrayOffset: Long): String? {
        return try {
            val addr = getHeapObjectAddr(byteArrayOffset)
            val lenAddr = addr + Constants.HEAP_PTR_LENGTH
            val buffer = readMemory(lenAddr, 4)
            val len = LEByteUtils.toInt(buffer)
            if (len <= 0 || len > 10000) return null  // 合理性检查
            val dataAddr = lenAddr + 4
            val data = readMemory(dataAddr, len)
            String(data)
        } catch (_: Throwable) {
            null
        }
    }

    /**
     * 根据 DynamicHub 在 .svm_heap 中的偏移解析类名。
     *
     * hubOffset 为解压后的真实 heap offset，而不是对象头中的原始压缩值。
     */
    fun resolveClassNameFromHubOffset(hubOffset: Long): String? {
        return try {
            if (hubOffset <= 0 || hubOffset > getHeapEndOffset()) return null
            getClassName(hubOffset)
        } catch (_: Throwable) {
            null
        }
    }

    /**
     * 根据对象头检查常量（即 `(rawHub >> 5)` 的比较值）解析类名。
     *
     * Student.equals 中常见的模式：`obj >> 5 == 258601`。
     * 这里的常量需要先左移 3 位还原为 heap offset，再解析类名。
     */
    fun resolveClassNameFromHubCheckValue(hubCheckValue: Long): String? {
        if (hubCheckValue <= 0) return null
        return resolveClassNameFromHubOffset(hubCheckValue shl 3)
    }

    private fun getClassName(hubOffset: Long): String {
        if (!classNameCache.containsKey(hubOffset)) {
            classNameCache[hubOffset] = try { readClassName(hubOffset) } catch (_: Exception) { null }
        }
        return classNameCache[hubOffset] ?: throw AnalyzerException(Messages.SVM_HEAP_OVERFLOW)
    }

    // Class-file names originate in CONSTANT_Utf8 entries with a u2 byte length.
    private fun readClassName(hubOffset: Long): String {
        if (hubOffset > getHeapEndOffset()) {
            throw AnalyzerException(Messages.SVM_HEAP_OVERFLOW)
        }

        // hub中存在一个name字段，其值指向一个java.lang.String对象
        val hubNameOffsetAddr = getHeapObjectAddr(hubOffset) + getHubNamePtrOffset()

        val buffer = readMemory(hubNameOffsetAddr, Constants.HEAP_PTR_LENGTH)
        // *8 左移3位，还原压缩指针
        val hubNameOffset = LEByteUtils.toInt(buffer).toLong() * 8
        if (hubNameOffset > getHeapEndOffset()) {
            throw AnalyzerException(Messages.SVM_HEAP_OVERFLOW)
        }

        return getStringOfString(hubNameOffset, 65535)
    }

    /**
     * `java.lang.Throwable` 存放异常消息的字段在对象里的偏移。
     *
     * `e.getMessage()` 在 native image 里没有调用，编译器把它内联成一次字段读取，
     * IR 里就是 `unresolved@[[异常对象, +, N]]`。要认出这个 N 是消息字段，
     * 唯一靠得住的办法是问二进制本身: 镜像里有编译好的 `Throwable.getMessage`,
     * 它的方法体就是"读第一个参数(即 this)的某个偏移再返回"。
     * 反汇编它、把那个偏移读出来 —— 各 JDK 版本、各对象布局都成立，
     * 比写死一个 8 强得多。
     *
     * 找不到就返回 null，调用方按不认识处理。
     */
    val throwableMessageFieldOffset: Long? by lazy { detectThrowableMessageFieldOffset() }

    private fun detectThrowableMessageFieldOffset(): Long? {
        val mapping = try { svmMapping() } catch (t: Throwable) { return null }
        if (!mapping.isAvailable()) return null
        val addr = mapping.methodsByQualifiedName(THROWABLE_GET_MESSAGE)
            .firstOrNull()?.address ?: return null

        val code = try { readMemory(addr, THROWABLE_GET_MESSAGE_SCAN_BYTES) } catch (t: Throwable) { return null }
        if (code.isEmpty()) return null
        val instructions = try { getCapstone().disasm(code, addr) } catch (t: Throwable) { return null }
        if (instructions.isNullOrEmpty()) return null

        // 方法体开头是栈溢出检查那几条，随后才是真正的字段读取。
        // 取第一条"从第一个参数寄存器加常量偏移处读"的指令。
        val thisRegister = firstParameterRegisterNames()
        val pattern = Regex("""\[\s*(\w+)\s*\+\s*(0x[0-9a-fA-F]+|\d+)\s*]""")
        for (insn in instructions) {
            val match = pattern.find(insn.opStr ?: "") ?: continue
            if (match.groupValues[1].lowercase() !in thisRegister) continue
            val text = match.groupValues[2]
            val offset = if (text.startsWith("0x")) text.removePrefix("0x").toLongOrNull(16)
                else text.toLongOrNull()
            if (offset != null && offset > 0) {
                Logger.INFO("Throwable message field offset detected: $offset (from $THROWABLE_GET_MESSAGE)")
                return offset
            }
        }
        return null
    }

    /** 调用约定里第一个参数(实例方法的 this)所在的寄存器，含各种宽度别名。 */
    protected open fun firstParameterRegisterNames(): Set<String> =
        if (binType == Constants.BinType.PE) setOf("rdx", "edx", "dx") else setOf("rdi", "edi", "di")

    /**
     * 把落在对象内部的堆地址反查成"哪个数组的第几个元素"。
     *
     * `getInstanceFromHeap` 只认对象的**起始**地址。而代码读静态数组元素时，
     * 指令里算出来的是"数组数据区起点 + 下标 * 元素宽度"，落在对象中间，
     * 查不到东西，整个读取就被降级成 `ignore_vlx_@[heap@N]` —— 一个内部标记，
     * 不是 Java，人也看不出它是什么。
     *
     * 镜像堆里对象是连着排的，数组对象头固定是 `[hub:4][length:4]`，数据紧随其后。
     * 所以从目标地址按 8 字节对齐往回找，第一个"类名以 `[` 开头、且数据区覆盖目标地址"
     * 的对象头，就是它所属的数组。判据全部来自二进制里记着的东西 ——
     * hub 指针、数组长度、元素类型决定的宽度，不依赖样本长什么样。
     *
     * 往回找的距离有上限：超过这个距离还没命中，就当查不到，宁可保持原样也不猜。
     */
    fun findArrayElementAt(offset: Long): ArrayElementRef? {
        if (offset <= 0 || offset > getHeapEndOffset()) return null

        var candidate = offset - (offset % Constants.OBJECT_ALIGNMENT)
        val lowest = maxOf(0L, offset - MAX_ARRAY_HEADER_SEARCH_BACK)
        while (candidate >= lowest) {
            val element = arrayElementOf(candidate, offset)
            if (element != null) return element
            candidate -= Constants.OBJECT_ALIGNMENT
        }
        return null
    }

    /** 假设 [objectOffset] 是数组对象头，判断 [target] 是不是它的某个元素。 */
    private fun arrayElementOf(objectOffset: Long, target: Long): ArrayElementRef? {
        val className = try {
            val raw = readMemoryInt(getHeapObjectAddr(objectOffset)).toLong() and 0xFFFFFFFFL
            if (raw == 0L) return null
            val hubOffset = (raw shr 5) shl 3
            if (hubOffset <= 0 || hubOffset > getHeapEndOffset()) return null
            getClassName(hubOffset)
        } catch (t: Throwable) {
            return null
        }
        if (!className.startsWith("[")) return null

        val elementWidth = arrayElementWidth(className) ?: return null
        val length = try {
            readMemoryInt(getHeapObjectAddr(objectOffset) + Constants.HEAP_PTR_LENGTH)
        } catch (t: Throwable) {
            return null
        }
        if (length < 0 || length > MAX_ARRAY_LENGTH) return null

        val dataStart = objectOffset + Constants.HEAP_PTR_LENGTH + Constants.ARRAY_LENGTH_LENGTH
        val dataEnd = dataStart + length.toLong() * elementWidth
        if (target < dataStart || target >= dataEnd) return null
        if ((target - dataStart) % elementWidth != 0L) return null

        // 走 getInstanceFromHeap 拿这个数组对象，让它和别处引用同一个对象时是同一个实例，
        // 代码生成阶段才能给出同一个变量名。
        val instance = getInstanceFromHeap(objectOffset)?.value as? InstanceInfo
            ?: InstanceInfo(objectOffset, 0, className)
        return ArrayElementRef(instance, className, length, (target - dataStart) / elementWidth, elementWidth)
    }

    /**
     * 数组元素在堆里占几个字节。基本类型按 JVM 规定的宽度，
     * 引用数组一律 4 字节 —— native image 用的是压缩指针，
     * 堆里的对象引用就是"堆内偏移 / 8"的 4 字节值。
     */
    private fun arrayElementWidth(className: String): Int? = when (className) {
        "[Z", "[B" -> 1
        "[C", "[S" -> 2
        "[I", "[F" -> 4
        "[J", "[D" -> 8
        else -> if (className.startsWith("[")) Constants.HEAP_PTR_LENGTH else null
    }

    /** 读数组的第 [index] 个元素。只支持基本类型数组，读不出来返回 null。 */
    fun readArrayElement(element: ArrayElementRef, index: Long): Long? {
        if (index < 0 || index >= element.length) return null
        val addr = getHeapObjectAddr(element.instance.offset) +
                Constants.HEAP_PTR_LENGTH + Constants.ARRAY_LENGTH_LENGTH + index * element.elementWidth
        return try {
            val buffer = readMemory(addr, element.elementWidth)
            if (buffer.size < element.elementWidth) return null
            var value = 0L
            for (i in element.elementWidth - 1 downTo 0) {
                value = (value shl 8) or (buffer[i].toLong() and 0xFF)
            }
            value
        } catch (t: Throwable) {
            null
        }
    }

    /** 读镜像堆里某个对象在给定字段偏移处的 1 字节无符号原始值。 */
    fun readHeapByte(objectOffset: Long, fieldOffset: Long): Int? {
        if (objectOffset <= 0 || objectOffset + fieldOffset >= getHeapEndOffset()) return null
        return try { readMemory(getHeapObjectAddr(objectOffset) + fieldOffset, 1).singleOrNull()?.toInt()?.and(0xff) } catch (t: Throwable) { null }
    }

    /** 读镜像堆里某个对象在给定字段偏移处的 4 字节原始值。 */
    fun readHeapWord(objectOffset: Long, fieldOffset: Long): Int? {
        if (objectOffset <= 0 || objectOffset + fieldOffset + 4 > getHeapEndOffset()) return null
        return try { readMemoryInt(getHeapObjectAddr(objectOffset) + fieldOffset) } catch (t: Throwable) { null }
    }

    /** 把字段里的压缩指针还原成目标对象的堆内偏移; 空引用返回 null。 */
    fun readHeapReference(objectOffset: Long, fieldOffset: Long): Long? {
        val raw = readHeapWord(objectOffset, fieldOffset) ?: return null
        if (raw == 0) return null
        val target = (raw.toLong() and 0xFFFFFFFFL) * 8
        return if (target in heapBaseOffset until getHeapEndOffset()) target else null
    }

    /**
     * Normalizes an absolute code pointer stored in the image heap (e.g., PE32+ vtable entries
     * stored as `ImageBase + RVA`) into the analyzer's code-address space (RVA for PE/ELF, VA for Mach-O).
     */
    fun normalizeCodePointer(raw: Long): Long =
        if (binType == Constants.BinType.PE && peImageBase != 0L && raw >= peImageBase && raw < peImageBase + memorySize) {
            raw - peImageBase
        } else {
            raw
        }

    private val chainedPointers by lazy { MachOChainedPointers(File(filePath).readBytes()) }
    internal fun readHeapCodePointer(objectOffset: Long, fieldOffset: Long): Long? {
        val address = getHeapObjectAddr(objectOffset) + fieldOffset
        val fixed = chainedPointers.resolve(address)
        if (chainedPointers.isMachO) return fixed?.takeIf { svmMapping().getMethodInfo(it) != null }
        val raw = runCatching { LEByteUtils.toLong(readMemory(address, 8)) }.getOrNull() ?: return null
        val normalized = normalizeCodePointer(raw)
        return normalized.takeIf { svmMapping().getMethodInfo(it) != null }
    }

    /** 这个堆对象的类名; 认不出返回 null。 */
    fun heapObjectClassName(objectOffset: Long): String? {
        return try {
            val raw = readMemoryInt(getHeapObjectAddr(objectOffset)).toLong() and 0xFFFFFFFFL
            if (raw == 0L) return null
            val hubOffset = (raw shr 5) shl 3
            if (hubOffset <= 0 || hubOffset > getHeapEndOffset()) return null
            getClassName(hubOffset)
        } catch (t: Throwable) { null }
    }

    /**
     * 从 [fromOffset] 这个对象出发，顺着引用字段找一个类名为 [className] 的对象。
     *
     * 镜像堆里对象之间的引用就是字段里存的压缩指针，顺着走即可。
     * 深度和字段范围都设了上限: 对象是紧挨着排的，字段扫过头会读到下一个对象身上，
     * 走太深也容易串到不相干的地方。找不到返回 null，不猜。
     */
    fun findReachableHeapObject(fromOffset: Long, className: String, maxDepth: Int = 4): Long? {
        val hubs = io.vlinx.image.analyzer.core.Hubs.of(this)
        val visited = HashSet<Long>()
        var frontier = listOf(fromOffset)
        visited.add(fromOffset)
        for (depth in 0..maxDepth) {
            val next = ArrayList<Long>()
            for (offset in frontier) {
                val cls = heapObjectClassName(offset)
                if (cls == className) return offset
                val maxField = cls?.let { hubs.instanceSize(it)?.toLong()?.minus(Constants.HEAP_PTR_LENGTH.toLong()) }
                    ?.takeIf { it >= FIRST_FIELD } ?: MAX_SCANNED_FIELD
                for (fieldOffset in FIRST_FIELD..maxField step Constants.HEAP_PTR_LENGTH.toLong()) {
                    val target = readHeapReference(offset, fieldOffset) ?: continue
                    if (visited.add(target)) next.add(target)
                }
            }
            if (next.isEmpty()) break
            frontier = next
        }
        return null
    }

    /**
     * 读这个对象里存着的文件描述符号。
     *
     * `java.io.FileDescriptor` 里真正有意义的只有一个 int 字段 `fd`，
     * 其余字段在镜像里都是默认值 0。所以扫它的 int 字段，
     * 取值落在标准流范围(1=stdout, 2=stderr)的那一个就是 fd。
     * 找到不止一个候选就返回 null —— 说不准的时候不要猜。
     */
    fun readStandardStreamFd(fileDescriptorOffset: Long): Int? {
        val maxField = io.vlinx.image.analyzer.core.Hubs.of(this).instanceSize("java.io.FileDescriptor")
            ?.toLong()?.minus(Constants.HEAP_PTR_LENGTH.toLong())
            ?.takeIf { it >= FIRST_FIELD } ?: MAX_SCANNED_FIELD
        val candidates = ArrayList<Int>()
        for (fieldOffset in FIRST_FIELD..maxField step Constants.HEAP_PTR_LENGTH.toLong()) {
            val value = readHeapWord(fileDescriptorOffset, fieldOffset) ?: continue
            if (value == STDOUT_FD || value == STDERR_FD) candidates.add(value)
        }
        return candidates.singleOrNull()
    }

    fun readMemory(addr: Long, length: Int): ByteArray {
        val from = addr.toInt()
        var to = from + length
        if (to > this.memorySize) {
            to = this.memorySize
        }

        return this.memory.copyOfRange(from, to)

//        val buffer = ByteArray(length)
//        synchronized(this.raf) {
//            this.raf.seek(addr)
//            this.raf.read(buffer)
//        }
//        return buffer
    }

    private fun removeFlags(offset: Long): Long {
        // [VLX-POINT] 由于offset最后两位是标志位，不是真正的索引值，因此需要and 0xFFFFFFFFFFFFFFFCL,而Java中的Long是有符号数，二进制0xFFFFFFFFFFFFFFFCL对应的值为-4
        return offset.and(-4L);
    }

    private fun getHeapObjectAddr(offsetInHeap: Long): Long {
        return this.svmHeapAddr - this.heapBaseOffset + offsetInHeap
    }

    /**
     * 自动探测堆基址偏移量 (heapBaseOffset)
     *
     * 原理：在 GraalVM Native Image 中，java.lang.Class 的 DynamicHub 是一个自引用对象——
     * 它的 hub 指针指向自己（因为 Class 的类就是 Class 本身）。
     *
     * 算法：扫描 .svm_heap 区段，对每个 8 字节对齐的位置 P，读取 hub 指针并解码：
     *   decoded = (raw >> 5) << 3
     * 如果 decoded == P + candidate，则 candidate 就是 heapBaseOffset 的候选值。
     * 再验证该对象的 name 字段是否为 "java.lang.Class" 来确认。
     */
    fun getHubNamePtrOffset(): Int {
        getHeapBaseOffset()
        return detectedHubNamePtrOffset
    }

    private fun detectHeapBaseOffset(): Long {
        if (svmHeapAddr == 0L || memorySize == 0) {
            Logger.WARN("Cannot detect heap base offset: heap not loaded yet, falling back to 0x100000")
            return 0x100000
        }

        val step = Constants.OBJECT_ALIGNMENT.toLong()
        val nameOffsets = intArrayOf(Constants.HUB_NAME_PTR_OFFSET, 28, 24, 36, 40, 20, 16, 44, 48)
        var sectionOffset = 0L

        while (sectionOffset < svmHeapSize - 48 - Constants.HEAP_PTR_LENGTH) {
            val memAddr = svmHeapAddr + sectionOffset
            if (memAddr + 4 > memorySize) break

            val raw = readMemoryInt(memAddr)
            if (raw == 0) {
                sectionOffset += step
                continue
            }

            val decoded = ((raw.toLong().and(0xFFFFFFFFL)) shr 5) shl 3
            val impliedCandidate = decoded - sectionOffset

            // 候选值必须为正数、页对齐（0x1000）且在合理范围内
            if (impliedCandidate > 0 && impliedCandidate <= 0x400000 && impliedCandidate % 0x1000 == 0L) {
                for (nameOff in nameOffsets) {
                    if (verifyClassDynamicHub(sectionOffset, impliedCandidate, nameOff)) {
                        detectedHubNamePtrOffset = nameOff
                        Logger.INFO("Detected heapBaseOffset = 0x${impliedCandidate.toString(16)} " +
                                "(DynamicHub at .svm_heap offset 0x${sectionOffset.toString(16)}, nameOffset=+$nameOff)")
                        return impliedCandidate
                    }
                }
            }

            sectionOffset += step
        }

        Logger.WARN("Failed to auto-detect heapBaseOffset, falling back to 0x100000")
        return 0x100000
    }

    /**
     * 验证 .svm_heap 中指定位置的对象是否为 java.lang.Class 的 DynamicHub。
     * 通过追踪 name 字段 → String 对象 → byte[] 数组 → 读取文本来验证。
     *
     * @param sectionOffset 对象在 .svm_heap 区段内的偏移
     * @param candidate 待验证的 heapBaseOffset
     */
    private fun verifyClassDynamicHub(sectionOffset: Long, candidate: Long, nameFieldOffset: Int = Constants.HUB_NAME_PTR_OFFSET): Boolean {
        try {
            val heapBase = svmHeapAddr - candidate

            // 读取 name 字段（在 DynamicHub 对象的 nameFieldOffset 偏移处）
            val nameAddr = svmHeapAddr + sectionOffset + nameFieldOffset
            if (nameAddr + Constants.HEAP_PTR_LENGTH > memorySize) return false

            val nameRaw = readMemoryInt(nameAddr)
            val nameOffset = nameRaw.toLong().and(0xFFFFFFFFL) * 8
            if (nameOffset == 0L) return false

            // String 对象地址
            val strAddr = heapBase + nameOffset
            if (strAddr < 0 || strAddr + Constants.FIRST_FIELD_OFFSET + Constants.HEAP_PTR_LENGTH >= memorySize) return false

            // 读取 String.value（byte[] 引用）
            val valueRaw = readMemoryInt(strAddr + Constants.FIRST_FIELD_OFFSET)
            val valueOffset = valueRaw.toLong().and(0xFFFFFFFFL) * 8
            if (valueOffset == 0L) return false

            // byte[] 数组地址
            val valueAddr = heapBase + valueOffset
            if (valueAddr < 0 || valueAddr + Constants.HEAP_PTR_LENGTH + 4 >= memorySize) return false

            // 数组布局：hub(4) + len(4) + data(len)
            val len = readMemoryInt(valueAddr + Constants.HEAP_PTR_LENGTH)
            if (len != 15) return false  // "java.lang.Class" 恰好 15 字节

            val dataAddr = valueAddr + Constants.HEAP_PTR_LENGTH + 4
            if (dataAddr + len > memorySize) return false

            val data = readMemory(dataAddr, len)
            val name = String(data)

            return name == Constants.CLASS_CLASS_NAME
        } catch (_: Throwable) {
            return false
        }
    }

    /**
     * 直接从内存地址读取一个 little-endian int，不做边界检查
     */
    private fun readMemoryInt(addr: Long): Int {
        val buf = readMemory(addr, 4)
        return LEByteUtils.toInt(buf)
    }

    fun buildHeap() {
        var scanOffset: Long = heapBaseOffset

        while (scanOffset < getHeapEndOffset()) {
            getInstanceFromHeap(scanOffset)?.let { println(it) }
            scanOffset += Constants.OBJECT_ALIGNMENT
        }

        println("HeapObjectsCount: ${this.heap.objects.size}")
    }

    /**
     * 初始化 SVM 方法映射。
     * 从 NativeImage 堆中提取 ImageCodeInfo 元数据，建立 地址→方法名 的映射表。
     * 此方法是幂等的，多次调用只会初始化一次。
     *
     * @return 成功映射的方法数量
     */
    fun initSvmMapping(): Int {
        if (svmMappingInitialized) return svmMethodMapping.getMappedMethods().size

        return try {
            val count = svmMethodMapping.build()
            svmMappingInitialized = true
            Logger.INFO("SVM method mapping initialized: $count method addresses resolved")
            io.vlinx.image.analyzer.core.ImageRuntimeProfile.logStartupProfile(this)
            count
        } catch (t: Throwable) {
            Logger.WARN("Failed to initialize SVM method mapping: ${t.message}")
            svmMappingInitialized = true  // 标记已尝试，避免重复失败
            0
        }
    }

    /**
     * 获取 SVM 元数据中的方法名。
     * 如果 SVM 映射尚未初始化，先初始化。
     * 仅当 r2 无法识别方法名（即 sym.func.XXXXX 格式）时才查询 SVM 映射。
     *
     * @param addr 方法的绝对地址
     * @return 方法全限定名，如果 SVM 中也没有映射则返回 null
     */
    private fun getSvmMethodName(addr: Long): String? {
        // 先检查 r2 给出的名字是否有意义（不是 sym.func.XXXXX 格式）
        val metaMethod = metaMethods[addr]
        if (metaMethod != null && !metaMethod.name.startsWith("sym.func.")) {
            return null  // r2 已给出有意义的名称，不需要覆盖
        }

        // 初始化 SVM 映射（幂等）
        initSvmMapping()

        return svmMethodMapping.getMethodName(addr)
    }

    /**
     * 获取 SVM 方法映射实例（供外部组件使用）
     */
    fun svmMapping(): SVMMethodMapping = svmMethodMapping

    // 获取和构建asmInsns
    // analyze构建irInsns
    /** Lightweight Method shell for CorePipeline (uses Capstone + SVM bounds, zero radare2 overhead). */
    internal fun getCoreMethod(addr: Long, name: String = ""): Method =
        this.methods[addr] ?: Method(this, addr, name)

    fun getMethod(
        addr: Long,
        parseSubMethod: Boolean = false,
        combine: Boolean = false,
        methodBaseAddr: Long = -1L
    ): Method? {
        this.methods[addr]?.let {
            return it
        }

        var methodBaseAddr = methodBaseAddr

        if (methodBaseAddr == -1L) {
            methodBaseAddr = addr
        }

        if (this.metaMethods[addr] == null) {
            analyzeMethodWithR2(addr)
        }

        val metaMethod = this.metaMethods[addr]!!

        // 使用 SVM 元数据中的下一个方法地址来限制当前方法的大小。
        // radare2 的 af 分析可能因跟踪 JMP 目标而把相邻函数/大型内联目标函数一起包含进来，
        // 导致函数大小被严重高估（如 testArray5 被误判为 ~1.5MB）。
        // SVM 方法映射中相邻方法的起始地址才是正确的边界。
        // 使用 min(r2Size, svmSize) 取两者中较小的值:
        // - r2 > svm: r2 因跟踪 JMP 高估 → svm 作上限
        // - r2 < svm: 先用 r2 范围，再按实际跳转和异常入口补齐遗漏的冷分支。
        val svmNextAddr = svmMethodMapping.getNextMethodAddr(addr)
        val r2Size = metaMethod.size
        var methodSize = if (svmNextAddr > addr) {
            val svmSize = (svmNextAddr - addr).toInt()
            if (svmSize != r2Size) {
                Logger.DEBUG("Method 0x${addr.toString(16)} size: r2=$r2Size, svm=$svmSize (using ${min(r2Size, svmSize)})")
            }
            min(r2Size, svmSize)
        } else r2Size

        if (svmNextAddr > addr + methodSize && svmNextAddr - addr <= 1_000_000) {
            val exceptionReturns = svmMethodMapping.exceptionIPEntriesInRange(addr, svmNextAddr)
                .associate { it.absoluteAddress to it.absoluteAddress + it.exceptionOffset }
            run {
                val complete = getCapstone().disasm(readMemory(addr, (svmNextAddr - addr).toInt()), addr)
                val dispatchCode = complete.map { io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Instruction(
                    it.address, it.size.toInt(), it.mnemonic, it.opStr) }.associateBy { it.address }
                val typedEntries = exceptionReturns.values.filter { it in addr + methodSize until svmNextAddr &&
                    NativeCatchDispatch.isTyped(dispatchCode, it, ::resolveClassNameFromHubCheckValue) }.toSet()
                val native = complete.map { NativeMethodExtent.Instruction(it.address, it.size.toInt(), it.mnemonic,
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(it.opStr)) }
                val terminating = native.filter { it.op == "call" && it.target?.let { target ->
                    val name = svmMethodMapping.getMethodName(target).orEmpty()
                    name.contains("ExceptionUnwind.unwindException") || name.startsWith("com.oracle.svm.core.code.FactoryThrowMethodHolder.")
                } == true }.map { it.address }.toSet()
                // Extend ordinary cold code only when complete native dataflow
                // proves that a scalar merge needs a definition outside the cut.
                // Runtime allocation/dispatch regions keep their separate lifting.
                val scalarCalls = dispatchCode.values.filter { it.op == "call" &&
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(it.args.firstOrNull().orEmpty())?.let { target ->
                        io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(this, target)?.returnType == "int"
                    } == true }.map { it.address }.toSet()
                val scalarTail = scalarCalls.isNotEmpty() &&
                    io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(this, addr)?.let { flow ->
                        io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues(flow, scalarCalls::contains)
                            .needsScalarMergesBeyond(addr + methodSize)
                    } == true
                val extended = NativeMethodExtent.end(native, addr, addr + methodSize, svmNextAddr, exceptionReturns,
                    terminating, typedEntries, followOrdinaryBranches = scalarTail)
                if (extended > addr + methodSize) {
                    Logger.DEBUG("Extended reachable native tail at 0x${addr.toString(16)} by ${extended - addr - methodSize} bytes")
                    methodSize = (extended - addr).toInt()
                }
            }
        }
        val endAddr = addr + methodSize

        // 尝试从 SVM 元数据中获取更有意义的方法名
        val methodName = getSvmMethodName(addr) ?: metaMethod.name

        val method = Method(this, addr, methodName)

        // TODO 直接使用r2的分析结果
        var buffer = this.readMemory(addr, methodSize)
        val instructions = getCapstone().disasm(buffer, methodBaseAddr)

        if (instructions.isNullOrEmpty()) {
            throw AnalyzerException("Can't disasm method at 0x${addr.toString(16)} of $filePath")
        }

        val first = instructions[0]


        for (insn in instructions) {
            method.addAsmInsn(insn)
        }

        method.startAddr = metaMethod.addr
        method.endAddr = endAddr
        method.r2CCode = metaMethod.cCode

        if (!combine) {
            this.methods[addr] = method
        }

        return method
    }

    private fun analyzeMethodWithR2(addr: Long) {
        val r2 = getR2pipe()
        r2.cmd("af @ $addr")
        r2.cmd("s @ $addr")
        val line = r2.cmd("afl.")
        val decoded = createMethaMethod(line)
        val metaMethod = decoded?.takeIf { it.addr == addr && it.size > 0 }
            ?: NativeMethodMetadata.choose(addr, decoded,
                svmMethodMapping.getMethodInfo(addr), svmMethodMapping.getNextMethodAddr(addr))
            ?: throw AnalyzerException("Can't parse method at 0x${addr.toString(16)}")
        metaMethods[addr] = metaMethod
        if (metaMethod !== decoded) Logger.DEBUG("Using exact SVM method bounds at 0x${addr.toString(16)}: ${metaMethod.size} bytes")
    }

    private fun buildMethods() {
        if (built) return
        // 从入口函数开始，一个个解析下去
        getMethod(this.mainAddr, true)
        built = true
    }

    abstract fun createCodeAnalyzer(options: AnalysisOptions, method: Method): ICodeAnalyzer

    fun getBinaryAddrPrefix(): Long {

        return when (this.binType) {
            Constants.BinType.PE ->
                peImageBase

            Constants.BinType.MACHO ->
                0x100000000L

            Constants.BinType.ELF ->
                // TODO 关于ELF地址前缀的确定
                0x0L

            else -> {
                throw Exception(Messages.UNKNOWN_BINARY_FILE)
            }
        }

    }

    @Volatile
    private var cachedJavaMainAddr: Long = 0L

    fun getJavaMainAddr(): Long {
        val cached = cachedJavaMainAddr
        if (cached != 0L) return cached

        // 优先通过 SVM 方法映射查找真正的 Java main 方法
        // svmCodeSection 是 __text 段的起始地址，NOT Java main 地址
        if (this.svmCodeSection != 0L) {
            val svmMainAddr = findJavaMainFromSvmMapping()
            if (svmMainAddr != 0L) {
                cachedJavaMainAddr = svmMainAddr
                Logger.INFO("Found Java main via SVM mapping at 0x${svmMainAddr.toString(16)}")
                return svmMainAddr
            }
            Logger.WARN("SVM mapping could not locate Java main, falling back to heuristic search")
        }

        // 回退：通过 C main → runCore0 → JavaMainSupport 调用链查找
        // 先尝试用 SVM 增强的方式
        try {
            val enhancedAddr = findJavaMainAddrEnhanced()
            if (enhancedAddr != 0L) {
                cachedJavaMainAddr = enhancedAddr
                Logger.INFO("Found Java main via enhanced search at 0x${enhancedAddr.toString(16)}")
                return enhancedAddr
            }
        } catch (t: Throwable) {
            Logger.WARN("Enhanced Java main search failed: ${t.message}")
        }

        // 最终回退：原始启发式方法
        return when (this.binType) {
            Constants.BinType.PE -> {
                try {
                    val defaultAddr = 0x1000L
                    getMethod(defaultAddr)
                    defaultAddr
                } catch (t: Throwable) {
                    this.findJavaMainAddr()
                }

            }

            Constants.BinType.ELF -> {
                try {
                    val defaultAddr = 0x4a000L
                    getMethod(defaultAddr)
                    defaultAddr
                } catch (t: Throwable) {
                    this.findJavaMainAddr()
                }
            }

            Constants.BinType.MACHO -> {
                try {
                    val defaultAddr = 0x4000L + Constants.MACHO_ADDR_PREFIX
                    getMethod(defaultAddr, false)
                    defaultAddr
                } catch (t: Throwable) {
                    try {
                        val defaultAddr = 0x3000L + Constants.MACHO_ADDR_PREFIX
                        getMethod(defaultAddr, false)
                        defaultAddr
                    } catch (t: Throwable) {
                        this.findJavaMainAddr()
                    }
                }
            }

            else -> {
                throw Exception(Messages.UNKNOWN_BINARY_FILE)
            }
        }
    }

    /**
     * 通过 SVM 方法映射查找 Java main 方法。
     *
     * 策略：
     * 1. 在所有已映射的方法中，查找名为 "main" 且属于用户类（非 SVM 内部类）的方法
     * 2. 如果用户的 main 被内联（很常见，因为 Hello.main 等简单方法会被内联到 runCore0），
     *    则查找 JavaMainWrapper.runCore0 的地址 — runCore0 包含了内联后的用户 main 代码
     *
     * 排除规则：排除 com.oracle.svm.*, org.graalvm.*, jdk.*, java.*, sun.* 等内部包下的 main 方法
     *
     * @return Java main 方法的绝对地址，如果找不到返回 0
     */
    private fun findJavaMainFromSvmMapping(): Long {
        try {
            // 直接构建 SVM 映射（不经过 initSvmMapping / getSvmMethodName，避免触发 getMethod）
            val count = svmMethodMapping.build()
            if (count == 0) return 0L

            svmMappingInitialized = true

            val internalPrefixes = listOf(
                "com.oracle.svm.", "org.graalvm.", "jdk.", "java.", "javax.", "sun.",
                "com.oracle.graal.", "jdk.internal.", "jdk.graal."
            )

            // 策略 1: 查找用户类的 main 方法（直接编译为独立方法的情况）
            for ((_, info) in svmMethodMapping.getMappedMethods()) {
                if (info.methodName != "main") continue

                val isInternal = internalPrefixes.any { info.className.startsWith(it) }
                if (isInternal) continue

                // 找到用户类的 main 方法
                Logger.INFO("SVM found user main: ${info.qualifiedName} at 0x${info.address.toString(16)}")
                this.javaMainAddr = info.address
                return info.address
            }

            // 策略 2: 用户 main 很可能被内联到 runCore0 中
            // 查找 JavaMainWrapper.runCore0 — 它包含了内联后的用户 main 代码
            Logger.INFO("User main not found as standalone method, looking for runCore0 (likely inlined)")
            for ((_, info) in svmMethodMapping.getMappedMethods()) {
                if (info.className == "com.oracle.svm.core.JavaMainWrapper" && info.methodName == "runCore0") {
                    Logger.INFO("SVM found runCore0 (user main inlined): ${info.qualifiedName} at 0x${info.address.toString(16)}")
                    this.javaMainAddr = info.address
                    return info.address
                }
            }

            Logger.WARN("Neither user main nor runCore0 found in SVM mapping")
            return 0L

        } catch (t: Throwable) {
            Logger.WARN("findJavaMainFromSvmMapping failed: ${t.message}")
            return 0L
        }
    }

    /**
     * 增强版 findJavaMainAddr：使用 SVM 方法名辅助调用链查找。
     * 当二进制文件没有本地符号时，brief() 返回 sub_0x... 无法匹配 runCore0 等名称。
     * 此方法先确保 SVM 映射已建立，然后在调用链中用 SVM 名称替代符号名进行匹配。
     *
     * @return Java main 方法的绝对地址，如果找不到返回 0
     */
    private fun findJavaMainAddrEnhanced(): Long {
        if (this.javaMainAddr != 0L) return this.javaMainAddr

        // 确保 SVM 映射已建立
        if (!svmMappingInitialized) {
            try {
                svmMethodMapping.build()
                svmMappingInitialized = true
            } catch (_: Throwable) { }
        }

        val entryAddr = when (this.binType) {
            Constants.BinType.MACHO -> this.mainAddr + Constants.MACHO_ADDR_PREFIX
            else -> this.mainAddr
        }

        val mainMethod = getMethod(entryAddr) ?: return 0L
        mainMethod.analyze()

        // 找到 C main 中的第一个 call（通常是 SVM 的入口包装）
        var nextMainAddr = 0L
        run main@{
            mainMethod.getBlockNodes().forEach { blockNode ->
                val calls = blockNode.value.insns.filterIsInstance<CallInsn>()
                if (calls.isNotEmpty()) {
                    nextMainAddr = calls.first().target
                    return@main
                }
            }
        }
        if (nextMainAddr == 0L) return 0L

        val nextMainMethod = getMethod(nextMainAddr) ?: return 0L
        nextMainMethod.analyze()

        // 在第二层中查找 runCore0（用符号名或 SVM 名称）
        var runCore0Addr = 0L
        run runCore0@{
            nextMainMethod.getBlockNodes().forEach { blockNode ->
                blockNode.value.insns.filterIsInstance<CallInsn>().forEach { call ->
                    val name = call.brief()
                    val svmName = svmMethodMapping.getMethodName(call.target) ?: ""
                    if (name.contains("runCore0") || svmName.contains("runCore0")) {
                        runCore0Addr = call.target
                        return@runCore0
                    }
                }
            }
        }
        if (runCore0Addr == 0L) return 0L

        // runCore0 本身可能包含内联的用户 main 代码
        // 先检查 runCore0 中是否有 JavaMainSupport 的调用（用户 main 未内联的情况）
        val runCore0Method = getMethod(runCore0Addr) ?: return 0L
        runCore0Method.analyze()

        var javaMainAddr = 0L
        run javaMain@{
            runCore0Method.getBlockNodes().forEach { blockNode ->
                blockNode.value.insns.filterIsInstance<CallInsn>().forEach { call ->
                    val name = call.brief()
                    val svmName = svmMethodMapping.getMethodName(call.target) ?: ""
                    if (name.contains("JavaMainSupport") || svmName.contains("JavaMainSupport")) {
                        javaMainAddr = call.target
                        return@javaMain
                    }
                }
            }
        }

        // 如果找到了 JavaMainSupport 调用，使用它；否则用 runCore0 本身（用户 main 被内联）
        if (javaMainAddr == 0L) {
            Logger.INFO("No JavaMainSupport call found in runCore0 — user main is likely inlined")
            javaMainAddr = runCore0Addr
        }

        this.javaMainAddr = javaMainAddr
        return javaMainAddr
    }

    fun getClassInstance(name: String, index: Int): ClassInstanceInfo? {
        return this.classInstances.get(name, index)
    }

    abstract fun getCapstone(): Capstone

    fun quitR2pipe() {
        r2pipeInstance?.cmd("quit")
        r2pipeInstance = null
    }
}
