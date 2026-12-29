package io.vlinx.image.analyzer.ir1.analysis
internal object NativeZeroExtended32 {
    fun prove(flow:NativeValueFlow,at:Long,location:NativeValueFlow.Location):Boolean {
        val todo=ArrayDeque<Pair<Long,NativeValueFlow.Location>>();todo.add(at to location)
        val seen=hashSetOf<Pair<Long,NativeValueFlow.Location>>();var root=false
        while(todo.isNotEmpty()) {
            val key=todo.removeLast();if(!seen.add(key))continue
            val defs=flow.reaching(key.first,key.second)
            if(defs.isEmpty())return false
            for(site in defs) {
                val i=flow.instructions[site]?:return false
                if(i.op.startsWith("cmov") || i.op=="call")return false
                val dest=NativeValueFlow.register(i.args[0])?:NativeValueFlow.stack(i.args[0])?:return false
                if(dest!=key.second)return false
                if(dest is NativeValueFlow.Location.Register && NativeScalarEntry.width(i.args[0])==4) { root=true;continue }
                if(i.op!="mov")return false
                val src=NativeValueFlow.register(i.args.last())?:NativeValueFlow.stack(i.args.last())?:return false
                if(src is NativeValueFlow.Location.Stack && src.bytes!=8)return false
                if(dest is NativeValueFlow.Location.Stack && dest.bytes!=8)return false
                if(src is NativeValueFlow.Location.Register && NativeScalarEntry.width(i.args.last())!=8)return false
                todo.add(site to src)
            }
        }
        return root
    }
}
