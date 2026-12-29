package io.vlinx.image.analyzer.test
import org.junit.jupiter.api.Test
import io.vlinx.image.analyzer.ir1.analysis.*
class NativeArrayExtentShapeTest {
 @Test fun exactSizesAndWrongWidths() {
 fun f(vararg c:String)=NativeValueFlow.create(c.mapIndexed { n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
 fun prove(flow:NativeValueFlow,at:Long,reg:String,width:Int)=NativeArrayExtentShape.prove(flow,at,reg,width) { _, v->v=="edi" }
 check(prove(f("mov ebp, edi","shl rbp, 2","lea rbp, [rbp + 15]","and rbp, -8","ret"),4,"rbp",4))
 check(prove(f("mov ebp, edi","lea rbp, [rbp*8 + 8]","ret"),2,"rbp",8))
 check(!prove(f("mov ebp, edi","lea rbp, [rbp*8 + 16]","ret"),2,"rbp",8))
 check(!prove(f("movsxd rbp, edi","lea rbp, [rbp*8 + 8]","ret"),2,"rbp",8))
 check(!prove(f("mov ebp, edi","shl ebp, 2","lea rbp, [rbp + 15]","and rbp, -8","ret"),4,"rbp",4))
 check(!prove(f("mov ebp, esi","shl rbp, 2","lea rbp, [rbp + 15]","and rbp, -8","ret"),4,"rbp",4))
}
}
