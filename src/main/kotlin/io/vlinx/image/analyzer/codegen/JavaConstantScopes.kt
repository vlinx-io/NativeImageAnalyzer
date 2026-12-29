package io.vlinx.image.analyzer.codegen

/** A unique textual assignment is constant only where its lexical block
 * encloses the use. A definition in one branch does not dominate their join. */
internal object JavaConstantScopes {
    fun dominates(lines:List<String>,definition:Int,use:Int):Boolean {
        if(definition !in lines.indices || use !in lines.indices || definition>=use)return false
        val stack=arrayListOf<Int>();var serial=0;var defining:List<Int>?=null
        for(i in 0..use) {
            val text=JavaQuotedText.mask(lines[i]).text.substringBefore("//")
            if(i==definition)defining=stack.toList()
            if(i>=definition && Regex("""^\s*(case\b|default\s*:)""").containsMatchIn(text))return false
            if(i==use)return defining?.let { d -> stack.size>=d.size && stack.take(d.size)==d }==true
            for(c in text)when(c) {
                '{' -> stack.add(serial++)
                '}' -> {if(stack.isEmpty())return false;stack.removeAt(stack.lastIndex)}
            }
        }
        return false
    }
}
