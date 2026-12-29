package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo

/** Caller binds only a reflection-proved instance receiver with a read-only
 * native body; field names and types originate in native layout evidence. */
internal object NativeInstanceFields {
    data class Field(val offset:Long,val name:String,val type:String)
    private data class Binding(val fields:Map<Long,Field>,val flow:NativeValueFlow)
    private val bindings=java.util.WeakHashMap<Method,Binding>()
    fun bindAll(methods:List<Method>, fields:List<Field>):Boolean {
        if(fields.any{!javax.lang.model.SourceVersion.isIdentifier(it.name)||javax.lang.model.SourceVersion.isKeyword(it.name)})return false
        if(fields.map{it.offset}.distinct().size!=fields.size)return false
        val prepared=methods.associateWith { method ->
            val native=NativeStaticInitialization.graph(method) ?: return false
            val flow=NativeValueFlow.create(native.instructions.values.toList(),entryArguments=true,
                exceptionTargets=native.exceptionTargets,terminatingCalls=native.terminatingCalls,preservedCalls=native.preservedCalls) ?: return false
            Binding(fields.associateBy{it.offset},flow)
        }
        bindings.putAll(prepared);return true
    }
    fun value(method:Method,at:Long,operand:String):Any? {
        val binding=bindings[method] ?: return null
        return read(binding.flow, binding.fields, at, operand)
    }
    internal fun read(flow:NativeValueFlow, fields:Map<Long,Field>, at:Long, operand:String):Any? {
        val instruction=flow.instructions[at]?.takeIf{it.op=="mov"} ?: return null
        val source=NativeValueFlow.memory(instruction.args.last()) ?: return null
        val parsed=NativeValueFlow.memory(operand) ?: return null
        if(source.base!=parsed.base||source.index!=parsed.index||source.offset!=parsed.offset||source.scale!=parsed.scale)return null
        if(source.index!=null||source.bytes!=4||NativeScalarEntry.register(flow,at,source.base,8)!="rdi")return null
        val field=fields[source.offset] ?: return null
        return when(field.type) {
            "int" -> io.vlinx.image.analyzer.ir0.analysis.data.NativeInstanceField(field.name, field.type)
            "long","byte","short","char","boolean","float","double" -> null
            else -> object:InstanceInfo(0,0,field.type) { override fun toString()="this.${field.name}" }
        }
    }
}
