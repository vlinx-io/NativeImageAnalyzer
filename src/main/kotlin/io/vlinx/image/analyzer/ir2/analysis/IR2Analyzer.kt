package io.vlinx.image.analyzer.ir2.analysis

import io.vlinx.image.analyzer.ExceptionHandlerDecoder
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.binfile.block.BreakBlockNode
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.ir1.stmt.IR1Stmt
import io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer

/**
 * IR2 语义结构层。
 *
 * 当前实现先提供最小骨架：
 * 1. 统一的 region 视图
 * 2. 基础 block / guard / loop 抽象
 * 3. 为后续类型语义恢复预留 TypeGuardRegion
 *
 * 目标是让质量提升正式前移到 CodeGen 之前，而不是继续堆积 Java 文本修补逻辑。
 */
class IR2Analyzer(
    private val method: Method,
    private val binaryFile: BinaryFile,
    private val typeHierarchy: Map<String, TypeHierarchyAnalyzer.TypeInfo> = emptyMap()
) {

    fun analyze(): IR2Method {
        val visited = HashSet<BlockNode>()
        val regions = mutableListOf<IR2Region>()
        buildExceptionRegions().forEach { regions.add(it) }
        buildRuntimeWrapperRegion()?.let { regions.add(it) }
        collectRegions(method.root, visited, regions)
        buildImplicitExceptionRegion(regions)?.let { regions.add(it) }
        buildEqualsRegion(regions)?.let { regions.add(0, it) }
        return IR2Method(method.name, resolveOwnerType(), regions)
    }

    private fun buildExceptionRegions(): List<IR2Region> {
        if (method.exceptionRegions.isEmpty()) return emptyList()
        // 同一个处理器入口可能被多个受保护区间共用，解码一次即可
        val decodedByHandler = HashMap<Long, ExceptionHandlerDecoder.DecodedHandler?>()
        return method.exceptionRegions.map { region ->
            val decoded = decodedByHandler.getOrPut(region.handlerAddr) {
                ExceptionHandlerDecoder.decode(method, region.handlerAddr)
            }
            IR2ExceptionRegion(
                tryStartAddr = region.tryStartAddr,
                tryEndAddr = region.tryEndAddr,
                handlerAddr = region.handlerAddr,
                catchClauses = decoded?.clauses.orEmpty().map {
                    IR2CatchClause(it.hubCheckValue, it.exceptionType, it.bodyAddr)
                }
            )
        }
    }

    private fun buildRuntimeWrapperRegion(): IR2RuntimeWrapperRegion? {
        val stmtBriefs = collectStmtBriefs()
        if (stmtBriefs.isEmpty()) return null

        val markers = linkedSetOf<String>()
        if (stmtBriefs.any { it.contains("JNIObjectHandles.pushLocalFrame") }) {
            markers += "jni-push-local-frame"
        }
        if (stmtBriefs.any { it.contains("JNINativeLinkage.getOrFindEntryPoint") }) {
            markers += "jni-linkage-entrypoint"
        }
        if (stmtBriefs.any { it.contains("ThreadLocalHandles.popFramesIncluding") }) {
            markers += "jni-pop-local-frame"
        }
        if (stmtBriefs.any { it.contains("call    r10") || it.contains("call r10") }) {
            markers += "indirect-call-r10"
        }

        if (markers.isEmpty()) return null

        val inlineCallees = method.inlineStacks.values
            .flatMap { stack ->
                if (stack.size <= 1) emptyList()
                else stack.dropLast(1).map { it.qualifiedName }
            }
            .filterNot { it == method.name }
            .distinct()
            .sorted()

        val internalStmtCount = stmtBriefs.count { brief ->
            brief.contains("com.oracle.svm.") ||
                brief.contains("JNIObjectHandles") ||
                brief.contains("JNINativeLinkage") ||
                brief.contains("ThreadLocalHandles") ||
                brief.contains("call    r10") ||
                brief.contains("call r10")
        }
        val isJniWrapper = markers.contains("jni-push-local-frame") &&
            markers.contains("jni-linkage-entrypoint")
        val dominantInternal = internalStmtCount * 2 >= stmtBriefs.size

        return IR2RuntimeWrapperRegion(
            kind = when {
                isJniWrapper -> "jni-runtime-wrapper"
                dominantInternal -> "runtime-wrapper"
                else -> "runtime-wrapper"
            },
            markers = markers.toList(),
            stmtCount = stmtBriefs.size,
            inlineCallees = inlineCallees
        )
    }

    private fun buildImplicitExceptionRegion(regions: List<IR2Region>): IR2ImplicitExceptionRegion? {
        val stmtBriefs = collectStmtBriefs()
        if (stmtBriefs.isEmpty()) return null

        // Detect which exception family from stmtBriefs patterns
        val hasExceptionRegions = method.exceptionRegions.isNotEmpty()
        val (kind, exceptionType, fallbackGuard) = when {
            // ArithmeticException / NullPointerException: require SVM exception region metadata
            hasExceptionRegions && stmtBriefs.any { it.contains("createDivisionByZeroException") } -> Triple(
                "division-by-zero-try-catch",
                "ArithmeticException",
                "implicit-arithmetic-guard"
            )
            hasExceptionRegions && stmtBriefs.any { it.contains("throwNewDivisionByZeroException") } -> Triple(
                "division-by-zero-try-catch",
                "ArithmeticException",
                "implicit-arithmetic-guard"
            )
            hasExceptionRegions && stmtBriefs.any { it.contains("throwNewArithmeticException") } -> Triple(
                "division-by-zero-try-catch",
                "ArithmeticException",
                "implicit-arithmetic-guard"
            )
            hasExceptionRegions && stmtBriefs.any { it.contains("createNullPointerException") } -> Triple(
                "null-pointer-try-catch",
                "NullPointerException",
                "implicit-null-guard"
            )
            hasExceptionRegions && stmtBriefs.any { it.contains("throwNewNullPointerException") } -> Triple(
                "null-pointer-try-catch",
                "NullPointerException",
                "implicit-null-guard"
            )
            // AIOOBE: GraalVM may not encode exception offsets, so allow detection from code patterns alone
            stmtBriefs.any { it.contains("createOutOfBoundsException") } -> Triple(
                "array-index-out-of-bounds-try-catch",
                "ArrayIndexOutOfBoundsException",
                "implicit-bounds-guard"
            )
            stmtBriefs.any { it.contains("throwNewArrayIndexOutOfBoundsException") } -> Triple(
                "array-index-out-of-bounds-try-catch",
                "ArrayIndexOutOfBoundsException",
                "implicit-bounds-guard"
            )
            stmtBriefs.any { it.contains("ArrayIndexOutOfBoundsException_constructor") } -> Triple(
                "array-index-out-of-bounds-try-catch",
                "ArrayIndexOutOfBoundsException",
                "implicit-bounds-guard"
            )
            else -> return null
        }

        val guardCondition = stmtBriefs.firstOrNull { brief ->
            Regex("""\b[A-Za-z_][A-Za-z0-9_]*\s*==\s*0\b""").containsMatchIn(brief) ||
                Regex("""\b0\s*==\s*[A-Za-z_][A-Za-z0-9_]*\b""").containsMatchIn(brief) ||
                brief.contains("&") && brief.contains("== 0")
        }?.trim() ?: fallbackGuard

        return IR2ImplicitExceptionRegion(
            kind = kind,
            exceptionType = exceptionType,
            guardCondition = guardCondition,
            handlerAddrs = method.exceptionRegions.map { it.handlerAddr }.distinct().sorted()
        )
    }

    private fun collectRegions(
        node: BlockNode,
        visited: MutableSet<BlockNode>,
        regions: MutableList<IR2Region>
    ) {
        if (!visited.add(node)) return

        when (node) {
            is IfBlockNode -> {
                val stmts = node.value.getStmts().asSequence().toList()
                val condition = recoverGuardCondition(node.header.value.getIR1(true), stmts)
                regions.add(
                    if (looksLikeTypeGuard(condition)) {
                        val semantic = resolveTypeGuard(condition)
                        IR2TypeGuardRegion(node.value.blockName(), condition, stmts.map { it.brief() }, semantic)
                    } else {
                        IR2GuardRegion(node.value.blockName(), condition, stmts.map { it.brief() })
                    }
                )
                node.getThenNode()?.let { collectRegions(it, visited, regions) }
                node.getElseNode()?.let { collectRegions(it, visited, regions) }
            }

            is WhileBlockNode -> {
                val loopShape = classifyLoopRegion(node)
                regions.add(
                    IR2LoopRegion(
                        blockName = node.value.blockName(),
                        loopKind = loopShape.loopKind,
                        condition = loopShape.condition,
                        bodyBlockName = loopShape.bodyBlockName,
                        followBlockName = loopShape.followBlockName,
                        altBodyBlockName = loopShape.altBodyBlockName
                    )
                )
                collectRegions(node.getLoopNode(), visited, regions)
            }

            else -> {
                val stmts = node.value.getStmts().asSequence().toList()
                if (stmts.isNotEmpty()) {
                    regions.add(IR2BlockRegion(node.value.blockName(), stmts.map { it.brief() }))
                }
            }
        }

        for (child in method.successors(node)) {
            collectRegions(child, visited, regions)
        }
    }

    private fun looksLikeTypeGuard(condition: String): Boolean {
        if (condition.contains(">> 5 ==") || condition.contains(">>5==")) return true
        if (condition.contains(">> 5 !=") || condition.contains(">>5!=")) return true
        return condition.contains("Boolean@") && condition.contains(".f[")
    }

    private fun normalizeCondition(raw: String): String {
        var text = raw.trim()
        if (text.isBlank()) return text

        val conditionalLine = text.lineSequence()
            .map { it.trim() }
            .filter { it.isNotEmpty() }
            .lastOrNull { it.startsWith("if(") || it.startsWith("if (") || it.startsWith("while(") || it.startsWith("while (") }
        if (conditionalLine != null) {
            text = conditionalLine
        }

        text = text.removeSuffix("{").trim().removeSuffix(";").trim()
        val wrappedCondition = Regex("""^(?:if|while)\s*\((.*)\)$""").matchEntire(text)
        if (wrappedCondition != null) {
            return wrappedCondition.groupValues[1].replace(Regex("""\s+"""), " ").trim()
        }
        return text.replace(Regex("""\s+"""), " ").trim()
    }

    private fun resolveTypeGuard(condition: String): IR2TypeGuardSemantic? {
        val hubCheck = Regex("""([A-Za-z_][A-Za-z0-9_]*)\s*>>\s*5\s*([!=]=)\s*(\d+)""").find(condition)
            ?: return null
        val subject = hubCheck.groupValues[1]
        val operator = hubCheck.groupValues[2]
        val hubCheckValue = hubCheck.groupValues[3].toLongOrNull() ?: return null
        val resolvedType = binaryFile.resolveClassNameFromHubCheckValue(hubCheckValue)
            ?: resolveOwnerType()?.className
        return IR2TypeGuardSemantic(
            subject = subject,
            expectedType = resolvedType,
            negated = operator == "!="
        )
    }

    private fun buildEqualsRegion(regions: List<IR2Region>): IR2EqualsRegion? {
        val simpleMethodName = method.name.substringAfterLast('.')

        val ownerType = resolveOwnerType()?.className ?: method.name.substringBeforeLast('.', "Object")
        val typeGuard = regions.filterIsInstance<IR2TypeGuardRegion>().firstOrNull()
        val parameterSymbol = typeGuard?.semantic?.subject
        val guardConditions = regions.mapNotNull { region ->
            when (region) {
                is IR2GuardRegion -> region.blockName to region.condition
                is IR2TypeGuardRegion -> if (region.semantic == null) region.blockName to region.condition else null
                else -> null
            }
        }
        val receiverSymbol = inferReceiverSymbol(parameterSymbol, guardConditions)

        val nullGuards = mutableListOf<IR2NullGuard>()
        val predicateGuards = mutableListOf<IR2PredicateGuard>()
        val fieldComparisons = mutableListOf<IR2Comparison>()
        val nestedFieldComparisons = mutableListOf<IR2Comparison>()

        for ((blockName, rawCondition) in guardConditions) {
            val condition = normalizeCondition(rawCondition)
            if (condition.isBlank()) continue

            val parsed = parseBinaryCondition(condition)
            if (parsed == null) {
                predicateGuards.add(
                    IR2PredicateGuard(
                        blockName = blockName,
                        predicate = normalizeOperand(condition)
                    )
                )
                continue
            }

            val left = normalizeOperand(parsed.left)
            val right = normalizeOperand(parsed.right)
            when {
                isNullLiteral(left) && !isNullLiteral(right) -> {
                    nullGuards.add(IR2NullGuard(blockName, right, parsed.operator))
                }

                !isNullLiteral(left) && isNullLiteral(right) -> {
                    nullGuards.add(IR2NullGuard(blockName, left, parsed.operator))
                }

                else -> {
                    val comparison = IR2Comparison(
                        blockName = blockName,
                        left = left,
                        operator = parsed.operator,
                        right = right,
                        category = classifyComparison(left, right, parameterSymbol, receiverSymbol),
                        semantic = inferNestedFieldSemantic(left, right)
                    )
                    if (isNestedFieldComparison(left, right)) {
                        nestedFieldComparisons.add(comparison)
                    } else {
                        fieldComparisons.add(comparison)
                    }
                }
            }
        }

        val allStmtBriefs = collectStmtBriefs()
        val nestedComparisons = allStmtBriefs.asSequence()
            .filter { it.contains("arrayRegionEqualsS1S1") || it.contains(".equals(") }
            .map { normalizeOperand(it) }
            .distinct()
            .toList()
        val comparisonKind = when {
            nestedComparisons.any { it.contains("arrayRegionEqualsS1S1") } -> "array-region-equals"
            nestedComparisons.any { it.contains(".equals(") } -> "equals-call"
            nestedFieldComparisons.isNotEmpty() -> "nested-field-compare"
            fieldComparisons.isNotEmpty() -> "field-compare"
            predicateGuards.isNotEmpty() -> "predicate-guard"
            else -> "guard-chain"
        }
        val semanticFields = inferSemanticFields(
            nullGuards = nullGuards,
            fieldComparisons = fieldComparisons,
            nestedFieldComparisons = nestedFieldComparisons
        )
        val semanticComparisons = inferSemanticComparisons(fieldComparisons, semanticFields)
        val semanticPattern = inferSemanticEqualsPattern(semanticComparisons)
        val isExplicitEqualsMethod = simpleMethodName == "equals"
        val isSemanticObjectComparator = semanticPattern != null
            && typeGuard?.semantic != null
            && method.getSortedParameters().size == 1
        if (!isExplicitEqualsMethod && !isSemanticObjectComparator) return null

        return IR2EqualsRegion(
            regionKind = if (isExplicitEqualsMethod) "equals-region" else "object-comparator-region",
            ownerType = ownerType,
            parameterType = typeGuard?.semantic?.expectedType ?: ownerType,
            receiverSymbol = receiverSymbol,
            parameterSymbol = parameterSymbol,
            typeGuardSemantic = typeGuard?.semantic,
            hasTypeGuard = typeGuard != null,
            guardCount = regions.count { it is IR2GuardRegion || it is IR2TypeGuardRegion },
            comparisonKind = comparisonKind,
            semanticFields = semanticFields,
            semanticComparisons = semanticComparisons,
            semanticPattern = semanticPattern,
            nullGuards = nullGuards,
            predicateGuards = predicateGuards,
            fieldComparisons = fieldComparisons,
            nestedFieldComparisons = nestedFieldComparisons,
            nestedComparisons = nestedComparisons
        )
    }

    private fun inferSemanticFields(
        nullGuards: List<IR2NullGuard>,
        fieldComparisons: List<IR2Comparison>,
        nestedFieldComparisons: List<IR2Comparison>
    ): List<IR2SemanticField> {
        val fields = linkedMapOf<String, MutableSet<String>>()

        fun mark(fieldPath: String?, role: String) {
            if (fieldPath.isNullOrBlank()) return
            fields.getOrPut(fieldPath) { linkedSetOf() }.add(role)
        }

        for (guard in nullGuards) {
            mark(topLevelFieldPath(guard.operand), "nullable-object")
        }
        for (comparison in fieldComparisons) {
            val leftTop = topLevelFieldPath(comparison.left)
            val rightTop = topLevelFieldPath(comparison.right)
            mark(leftTop, "value-field")
            mark(rightTop, "value-field")
        }
        for (comparison in nestedFieldComparisons) {
            val semantic = comparison.semantic ?: continue
            val leftTop = topLevelFieldPath(comparison.left)
            val rightTop = topLevelFieldPath(comparison.right)
            semantic.kind.split('+').forEach { kind ->
                when (kind) {
                    "string-coder-guard", "string-length-guard" -> {
                        mark(leftTop, "string-like")
                        mark(rightTop, "string-like")
                    }
                }
            }
        }

        return fields.entries.map { (fieldPath, roles) ->
            IR2SemanticField(fieldPath, roles.toList())
        }
    }

    private fun topLevelFieldPath(operand: String): String? {
        return Regex("""([A-Za-z_][A-Za-z0-9_]*\.field@\+(?:0x[0-9a-fA-F]+|\d+))""")
            .find(operand)
            ?.groupValues
            ?.get(1)
    }

    private fun inferSemanticComparisons(
        fieldComparisons: List<IR2Comparison>,
        semanticFields: List<IR2SemanticField>
    ): List<IR2SemanticComparison> {
        val fieldByPath = semanticFields.associateBy { it.fieldPath }
        return fieldComparisons.mapNotNull { comparison ->
            val leftTop = topLevelFieldPath(comparison.left) ?: return@mapNotNull null
            val rightTop = topLevelFieldPath(comparison.right) ?: return@mapNotNull null
            val leftField = fieldByPath[leftTop] ?: return@mapNotNull null
            val rightField = fieldByPath[rightTop] ?: return@mapNotNull null
            val alias = leftField.alias.takeIf { it == rightField.alias } ?: leftField.alias
            IR2SemanticComparison(
                blockName = comparison.blockName,
                alias = alias,
                kind = classifySemanticComparisonKind(leftField.roles),
                operator = comparison.operator,
                leftFieldPath = leftTop,
                rightFieldPath = rightTop
            )
        }.distinctBy { it.alias }
    }

    private fun classifySemanticComparisonKind(roles: List<String>): String {
        return when {
            roles.contains("string-like") -> "string-field"
            roles.contains("nullable-object") -> "object-field"
            roles.contains("value-field") -> "scalar-field"
            else -> "field"
        }
    }

    private fun inferSemanticEqualsPattern(
        semanticComparisons: List<IR2SemanticComparison>
    ): IR2SemanticEqualsPattern? {
        if (semanticComparisons.isEmpty()) return null
        val scalarAliases = semanticComparisons.filter { it.kind == "scalar-field" }.map { it.alias }.distinct()
        val stringAliases = semanticComparisons.filter { it.kind == "string-field" }.map { it.alias }.distinct()
        val objectAliases = semanticComparisons.filter { it.kind == "object-field" }.map { it.alias }.distinct()
        return IR2SemanticEqualsPattern(
            kind = "value-object-equals",
            scalarAliases = scalarAliases,
            stringAliases = stringAliases,
            objectAliases = objectAliases
        )
    }

    private fun recoverGuardCondition(rawHeader: String, stmts: List<IR1Stmt>): String {
        val stmtCondition = stmts.asReversed().asSequence()
            .map { it.brief().trim() }
            .firstOrNull { it.startsWith("if(") || it.startsWith("if (") }
        if (stmtCondition != null) return normalizeCondition(stmtCondition)

        val headerCondition = normalizeCondition(rawHeader)
        if (headerCondition.isNotBlank()) return headerCondition

        return rawHeader.lineSequence()
            .map { it.trim() }
            .lastOrNull { it.startsWith("if(") || it.startsWith("if (") }
            ?.let { normalizeCondition(it) }
            ?: headerCondition
    }

    private fun recoverLoopCondition(node: WhileBlockNode): String {
        val rawCondition = when (node.type) {
            // do-while 的条件在 latch 块的收尾判断上。这里要的是"最后一条判断"，
            // 不是"最后一条语句" —— latch 块末尾也可能是一条普通赋值，
            // 拿它当循环条件会渲染出 `while(a.f[8] = rbp)` 这种东西。
            WhileBlockNode.Type.DO_WHILE -> node.latch.value.lastStmt()
                ?.brief()
                ?.takeIf { looksLikeCondition(it.trim()) }
                .orEmpty()

            WhileBlockNode.Type.WHILE_TRUE -> "while(true)"
            WhileBlockNode.Type.WHILE -> node.header.value.getIR1(true)
        }
        val stmtCondition = when (node.type) {
            WhileBlockNode.Type.DO_WHILE -> node.latch.value.getStmts().asSequence().toList()
            else -> node.header.value.getStmts().asSequence().toList()
        }.asReversed().asSequence()
            .map { it.brief().trim() }
            .firstOrNull { looksLikeCondition(it) }

        val recovered = normalizeCondition(stmtCondition ?: rawCondition)
        return if (recovered.isBlank()) "true" else recovered
    }

    private fun looksLikeCondition(text: String): Boolean {
        return text.startsWith("if(") || text.startsWith("if (") ||
                text.startsWith("while(") || text.startsWith("while (")
    }

    private fun classifyLoopRegion(node: WhileBlockNode): IR2LoopShape {
        val loopNode = node.getLoopNode()
        val baseFollow = recoverLoopFollowNode(node, loopNode)
        val altBody = node.altLoop?.getUpdatedNode()?.value?.blockName()

        // 头块是纯守卫(除末尾条件外没有别的语句), 一支 break 一支继续, 才能写成 `while (cond) { 继续支 }`。
        // 头块里还有别的语句时, 那些语句是循环体的一部分(Graal 旋转过的循环: 体在头块, 条件在末尾,
        // 回边先经过搬运循环变量的小块) —— 写成 while(cond) 会把体丢到循环外, 只剩搬运(fibonacci 实测)。
        if (node.type == WhileBlockNode.Type.WHILE_TRUE && loopNode is IfBlockNode && loopNode.type == IfBlockNode.Type.IF_THEN_ELSE
            && (System.getenv("NIA_EXP_OLD_GUARD") == "1" || headerIsPureGuard(loopNode))) {
            val thenNode = loopNode.getThenNode()
            val elseNode = loopNode.getElseNode()
            val breakInThen = thenNode is BreakBlockNode
            val breakInElse = elseNode is BreakBlockNode
            if (breakInThen.xor(breakInElse)) {
                val bodyNode = if (breakInThen) elseNode else thenNode
                var condition = recoverGuardCondition(loopNode.header.value.getIR1(true), loopNode.value.getStmts().asSequence().toList())
                condition = foldGuardRegisterAssigns(loopNode, condition)
                if (breakInThen) {
                    condition = negateSimpleCondition(condition)
                }
                return IR2LoopShape(
                    loopKind = "while",
                    condition = condition.ifBlank { "true" },
                    bodyBlockName = bodyNode?.value?.blockName() ?: loopNode.value.blockName(),
                    followBlockName = baseFollow,
                    altBodyBlockName = altBody
                )
            }
        }

        return IR2LoopShape(
            loopKind = when {
                node.bothBranchesLoop -> "while-true-branching"
                node.type == WhileBlockNode.Type.WHILE -> "while"
                node.type == WhileBlockNode.Type.DO_WHILE -> "do-while"
                else -> "while-true"
            },
            condition = recoverLoopCondition(node),
            bodyBlockName = loopNode.value.blockName(),
            followBlockName = baseFollow,
            altBodyBlockName = altBody
        )
    }

    /**
     * 头块除末尾的条件外是否没有别的语句。允许的例外: 给寄存器赋值、且条件文本里读到这个寄存器的
     * 语句(`rax = eax; if (rax < x)`), 代码生成会把它折进条件。
     */
    /** 头块里喂给条件的寄存器赋值(`rax = ret_0; if (rax > i)`)折进条件文本, 它们不会再被输出 */
    private fun foldGuardRegisterAssigns(header: IfBlockNode, condition: String): String {
        var text = condition
        val stmts = header.value.getStmts().asSequence().toList()
        val last = stmts.lastOrNull() ?: return text
        for (st in stmts.asReversed()) {
            if (st === last || st.removable || st !is io.vlinx.image.analyzer.ir1.stmt.AssignStmt) continue
            val lhs = st.variable.toString().trim()
            val rhs = st.value?.toString()?.trim() ?: continue
            if (lhs.startsWith("sp_") || lhs.contains('[') || lhs.contains('.')) continue
            text = text.replace(Regex("\\b${Regex.escape(lhs)}\\b"), Regex.escapeReplacement(rhs))
        }
        return text
    }

    private fun headerIsPureGuard(header: IfBlockNode): Boolean {
        val stmts = header.value.getStmts().asSequence().toList()
        val last = stmts.lastOrNull() ?: return true
        val condText = last.brief()
        for (st in stmts) {
            if (st === last || st.removable) continue
            if (st is io.vlinx.image.analyzer.ir1.stmt.AssignStmt) {
                val lhs = st.variable.toString().trim()
                if (!lhs.startsWith("sp_") && !lhs.contains('[') && !lhs.contains('.')
                    && Regex("\\b${Regex.escape(lhs)}\\b").containsMatchIn(condText)) continue
            }
            return false
        }
        return true
    }

    private fun recoverLoopFollowNode(node: WhileBlockNode, loopNode: BlockNode): String? {
        val directFollow = node.getFollowNode()?.getUpdatedNode()
        if (directFollow != null && directFollow !is BreakBlockNode) {
            return directFollow.value.blockName()
        }

        return method.successors(node)
            .asSequence()
            .map { it.getUpdatedNode() }
            .firstOrNull { it != loopNode && it !is BreakBlockNode }
            ?.value
            ?.blockName()
            ?: directFollow?.value?.blockName()
    }

    private fun negateSimpleCondition(condition: String): String {
        val text = condition.trim()
        val match = Regex("""^(.+?)\s*(>=|<=|==|!=|>|<)\s*(.+)$""").matchEntire(text) ?: return "!($text)"
        val replacement = when (match.groupValues[2]) {
            ">" -> "<="
            "<" -> ">="
            ">=" -> "<"
            "<=" -> ">"
            "==" -> "!="
            "!=" -> "=="
            else -> return "!($text)"
        }
        return "${match.groupValues[1].trim()} $replacement ${match.groupValues[3].trim()}"
    }

    private fun inferReceiverSymbol(
        parameterSymbol: String?,
        guardConditions: List<Pair<String, String>>
    ): String? {
        val counts = linkedMapOf<String, Int>()
        for ((_, condition) in guardConditions) {
            extractBaseSymbols(condition).forEach { symbol ->
                if (symbol == parameterSymbol) return@forEach
                counts[symbol] = (counts[symbol] ?: 0) + 1
            }
        }
        return counts.maxByOrNull { it.value }?.key
    }

    private fun extractBaseSymbols(condition: String): List<String> {
        val matches = Regex("""unresolved@\[\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*,""")
            .findAll(condition)
            .map { it.groupValues[1] }
            .toList()
        if (matches.isNotEmpty()) return matches
        return Regex("""\b(r(?:di|si|ax|bx|cx|dx|8|9|10|11|12|13|14|15)|e(?:di|si|ax|bx|cx|dx))\b""")
            .findAll(condition)
            .map { it.value }
            .toList()
    }

    private fun parseBinaryCondition(condition: String): ParsedBinaryCondition? {
        val match = Regex("""^\s*(.+?)\s*(==|!=)\s*(.+?)\s*$""").find(removeWrappingParens(condition))
            ?: return null
        return ParsedBinaryCondition(
            left = removeWrappingParens(match.groupValues[1]),
            operator = match.groupValues[2],
            right = removeWrappingParens(match.groupValues[3])
        )
    }

    private fun removeWrappingParens(raw: String): String {
        var text = raw.trim()
        while (text.startsWith("(") && text.endsWith(")")) {
            val inner = text.substring(1, text.length - 1).trim()
            if (inner.isBlank()) return ""
            text = inner
        }
        return text
    }

    private fun normalizeOperand(raw: String): String {
        var text = removeWrappingParens(raw)
        if (text == "0") return "null"

        text = Regex("""unresolved@\[\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*,\s*\+\s*,\s*(0x[0-9a-fA-F]+|\d+)\s*\]\]""")
            .replace(text) { match ->
                "${match.groupValues[1]}.field@+${match.groupValues[2]}"
            }
        text = Regex("""unresolved@\[\[(.+?)\]\]""")
            .replace(text) { match ->
                "mem[${match.groupValues[1].replace(", ", " ")}]"
            }
        text = text.replace(".f[", ".field[")
        return text.replace(Regex("""\s+"""), " ").trim()
    }

    private fun isNullLiteral(operand: String): Boolean {
        return operand == "0" || operand == "null"
    }

    private fun classifyComparison(
        left: String,
        right: String,
        parameterSymbol: String?,
        receiverSymbol: String?
    ): String {
        val fieldLike = left.contains("field@+") || right.contains("field@+") ||
                left.contains(".field[") || right.contains(".field[")
        if (fieldLike) return "field"

        val touchesParameter = parameterSymbol != null && (left.contains(parameterSymbol) || right.contains(parameterSymbol))
        val touchesReceiver = receiverSymbol != null && (left.contains(receiverSymbol) || right.contains(receiverSymbol))
        return when {
            touchesParameter && touchesReceiver -> "cross-object"
            touchesParameter || touchesReceiver -> "object-compare"
            else -> "value"
        }
    }

    private fun isNestedFieldComparison(left: String, right: String): Boolean {
        return hasNestedFieldPath(left) || hasNestedFieldPath(right)
    }

    private fun hasNestedFieldPath(operand: String): Boolean {
        return operand.contains(".field[")
    }

    private fun inferNestedFieldSemantic(left: String, right: String): IR2ComparisonSemantic? {
        val kinds = linkedSetOf<String>()
        val semanticLeft = normalizeNestedSemanticOperand(left, kinds)
        val semanticRight = normalizeNestedSemanticOperand(right, kinds)
        if (kinds.isEmpty()) return null
        return IR2ComparisonSemantic(
            kind = kinds.joinToString("+"),
            left = semanticLeft,
            right = semanticRight
        )
    }

    private fun normalizeNestedSemanticOperand(operand: String, kinds: MutableSet<String>): String {
        var text = operand
        if (text.contains(".field[12]")) {
            text = text.replace(".field[12]", ".string.coder")
            kinds.add("string-coder-guard")
        }
        if (text.contains(".field[4].field[4]")) {
            text = text.replace(".field[4].field[4]", ".string.value.length")
            kinds.add("string-length-guard")
        }
        return text
    }

    private fun collectStmtBriefs(): List<String> {
        val visited = HashSet<BlockNode>()
        val briefs = mutableListOf<String>()
        val dfs = method.depthFirstPreOrder(method.root)
        for (node in dfs) {
            if (!visited.add(node)) continue
            node.value.getStmts().forEach { briefs.add(it.brief()) }
        }
        return briefs
    }

    private fun resolveOwnerType(): TypeHierarchyAnalyzer.TypeInfo? {
        val className = method.name.substringBeforeLast('.', missingDelimiterValue = "")
        if (className.isBlank()) return null
        return typeHierarchy[className]
    }
}

data class IR2Method(
    val methodName: String,
    val ownerType: TypeHierarchyAnalyzer.TypeInfo?,
    val regions: List<IR2Region>
) {
    fun render(brief: Boolean = false): String {
        val builder = StringBuilder()
        builder.appendLine("IR2Method $methodName")
        ownerType?.let {
            val interfaces = if (it.interfaces.isEmpty()) "" else " implements ${it.interfaces.joinToString(", ")}"
            val superPart = it.superClassName?.let { superName -> " extends $superName" } ?: ""
            builder.appendLine("owner ${it.className}$superPart$interfaces")
        }
        for (region in regions) {
            builder.appendLine(region.render(brief))
        }
        return builder.toString().trimEnd()
    }
}

private data class IR2LoopShape(
    val loopKind: String,
    val condition: String,
    val bodyBlockName: String,
    val followBlockName: String?,
    val altBodyBlockName: String?
)

sealed interface IR2Region {
    fun render(brief: Boolean = false): String
}

data class IR2EqualsRegion(
    val regionKind: String,
    val ownerType: String,
    val parameterType: String,
    val receiverSymbol: String?,
    val parameterSymbol: String?,
    val typeGuardSemantic: IR2TypeGuardSemantic?,
    val hasTypeGuard: Boolean,
    val guardCount: Int,
    val comparisonKind: String,
    val semanticFields: List<IR2SemanticField>,
    val semanticComparisons: List<IR2SemanticComparison>,
    val semanticPattern: IR2SemanticEqualsPattern?,
    val nullGuards: List<IR2NullGuard>,
    val predicateGuards: List<IR2PredicateGuard>,
    val fieldComparisons: List<IR2Comparison>,
    val nestedFieldComparisons: List<IR2Comparison>,
    val nestedComparisons: List<String>
) : IR2Region {
    override fun render(brief: Boolean): String {
        return if (brief) {
            "$regionKind $ownerType param=$parameterType guards=$guardCount null-checks=${nullGuards.size} field-compares=${fieldComparisons.size} nested-field-compares=${nestedFieldComparisons.size} nested=${nestedComparisons.size} compare=$comparisonKind"
        } else {
            buildString {
                appendLine("$regionKind $ownerType")
                appendLine("  parameter-type $parameterType")
                receiverSymbol?.let { appendLine("  receiver-symbol $it") }
                parameterSymbol?.let { appendLine("  parameter-symbol $it") }
                appendLine("  type-guard $hasTypeGuard")
                typeGuardSemantic?.let {
                    val negation = if (it.negated) "!" else ""
                    appendLine("  type-guard-semantic ${negation}${it.subject} instanceof ${it.expectedType ?: "?"}")
                }
                appendLine("  guard-count $guardCount")
                appendLine("  compare-kind $comparisonKind")
                for (field in semanticFields) {
                    appendLine("  semantic-field ${field.render()}")
                }
                for (comparison in semanticComparisons) {
                    appendLine("  semantic-compare ${comparison.render()}")
                }
                semanticPattern?.let {
                    appendLine("  semantic-pattern ${it.render()}")
                }
                for (guard in nullGuards) {
                    appendLine("  null-guard ${guard.render()}")
                }
                for (guard in predicateGuards) {
                    appendLine("  predicate-guard ${guard.render()}")
                }
                for (comparison in fieldComparisons) {
                    appendLine("  ${comparison.category}-compare ${comparison.render()}")
                }
                for (comparison in nestedFieldComparisons) {
                    appendLine("  nested-field-compare ${comparison.render()}")
                    comparison.renderSemantic()?.let { appendLine("  nested-field-semantic $it") }
                }
                for (nested in nestedComparisons) {
                    appendLine("  nested-compare $nested")
                }
            }.trimEnd()
        }
    }
}

data class IR2NullGuard(
    val blockName: String,
    val operand: String,
    val operator: String
) {
    fun render(): String {
        return "$blockName $operand $operator null"
    }
}

data class IR2PredicateGuard(
    val blockName: String,
    val predicate: String
) {
    fun render(): String {
        return "$blockName $predicate"
    }
}

data class IR2Comparison(
    val blockName: String,
    val left: String,
    val operator: String,
    val right: String,
    val category: String,
    val semantic: IR2ComparisonSemantic? = null
) {
    fun render(): String {
        return "$blockName $left $operator $right"
    }

    fun renderSemantic(): String? {
        val semanticInfo = semantic ?: return null
        return "$blockName ${semanticInfo.left} $operator ${semanticInfo.right} kind=${semanticInfo.kind}"
    }
}

data class IR2ComparisonSemantic(
    val kind: String,
    val left: String,
    val right: String
)

data class IR2SemanticField(
    val fieldPath: String,
    val roles: List<String>
) {
    val alias: String = defaultAlias()

    fun render(): String {
        return "$fieldPath alias=$alias roles=${roles.joinToString(",")}" 
    }

    private fun defaultAlias(): String {
        val offset = Regex("""\.field@\+(0x[0-9a-fA-F]+|\d+)""")
            .find(fieldPath)
            ?.groupValues
            ?.get(1)
            ?: return fieldPath
        val normalized = if (offset.startsWith("0x", ignoreCase = true)) {
            offset.lowercase()
        } else {
            "0x${offset.toLongOrNull()?.toString(16) ?: offset}"
        }
        return when {
            roles.contains("string-like") -> "stringField_$normalized"
            else -> "field_$normalized"
        }
    }
}

data class IR2SemanticComparison(
    val blockName: String,
    val alias: String,
    val kind: String,
    val operator: String,
    val leftFieldPath: String,
    val rightFieldPath: String
) {
    fun render(): String {
        return "$blockName alias=$alias kind=$kind operator:$operator left=$leftFieldPath right=$rightFieldPath"
    }
}

data class IR2SemanticEqualsPattern(
    val kind: String,
    val scalarAliases: List<String>,
    val stringAliases: List<String>,
    val objectAliases: List<String>
) {
    fun render(): String {
        val parts = mutableListOf("kind=$kind")
        if (scalarAliases.isNotEmpty()) parts += "scalar=${scalarAliases.joinToString(",")}" 
        if (stringAliases.isNotEmpty()) parts += "string=${stringAliases.joinToString(",")}" 
        if (objectAliases.isNotEmpty()) parts += "object=${objectAliases.joinToString(",")}" 
        return parts.joinToString(" ")
    }
}

private data class ParsedBinaryCondition(
    val left: String,
    val operator: String,
    val right: String
)

data class IR2BlockRegion(
    val blockName: String,
    val stmts: List<String>
) : IR2Region {
    override fun render(brief: Boolean): String {
        return if (brief) {
            "block $blockName stmts=${stmts.size}"
        } else {
            buildString {
                appendLine("block $blockName")
                for (stmt in stmts) appendLine("  $stmt")
            }.trimEnd()
        }
    }
}

data class IR2GuardRegion(
    val blockName: String,
    val condition: String,
    val stmts: List<String>
) : IR2Region {
    override fun render(brief: Boolean): String {
        return if (brief) {
            "guard $blockName if($condition)"
        } else {
            buildString {
                appendLine("guard $blockName if($condition)")
                for (stmt in stmts) appendLine("  $stmt")
            }.trimEnd()
        }
    }
}

data class IR2TypeGuardRegion(
    val blockName: String,
    val condition: String,
    val stmts: List<String>,
    val semantic: IR2TypeGuardSemantic?
) : IR2Region {
    override fun render(brief: Boolean): String {
        return if (brief) {
            semantic?.let {
                val negation = if (it.negated) "!" else ""
                "type-guard $blockName if(${negation}${it.subject} instanceof ${it.expectedType ?: "?"})"
            } ?: "type-guard $blockName if($condition)"
        } else {
            buildString {
                appendLine("type-guard $blockName if($condition)")
                semantic?.let {
                    val negation = if (it.negated) "!" else ""
                    appendLine("  semantic ${negation}${it.subject} instanceof ${it.expectedType ?: "?"}")
                }
                for (stmt in stmts) appendLine("  $stmt")
            }.trimEnd()
        }
    }
}

data class IR2TypeGuardSemantic(
    val subject: String,
    val expectedType: String?,
    val negated: Boolean
)

data class IR2LoopRegion(
    val blockName: String,
    val loopKind: String,
    val condition: String,
    val bodyBlockName: String,
    val followBlockName: String?,
    val altBodyBlockName: String?
) : IR2Region {
    override fun render(brief: Boolean): String {
        return if (brief) {
            buildString {
                append("loop $blockName kind=$loopKind cond=$condition body=$bodyBlockName")
                followBlockName?.let { append(" follow=$it") }
                altBodyBlockName?.let { append(" alt=$it") }
            }
        } else {
            buildString {
                append("loop $blockName kind=$loopKind cond=$condition body=$bodyBlockName")
                append(" follow=${followBlockName ?: "<none>"}")
                altBodyBlockName?.let { append(" alt=$it") }
            }
        }
    }
}

/**
 * 一条从处理器入口机器码里解码出来的 catch 子句。
 *
 * @param hubCheckValue 机器码里与异常对象类型头比较的常量
 * @param exceptionType 由 hubCheckValue 反查出的异常类名，查不到时为 null
 * @param bodyAddr 该 catch 代码体的入口地址
 */
data class IR2CatchClause(
    val hubCheckValue: Long,
    val exceptionType: String?,
    val bodyAddr: Long
) {
    fun render(): String {
        val type = exceptionType ?: "hub#${hubCheckValue.toString(16)}"
        return "$type@0x${bodyAddr.toString(16)}"
    }
}

data class IR2ExceptionRegion(
    val tryStartAddr: Long,
    val tryEndAddr: Long,
    val handlerAddr: Long,
    val catchClauses: List<IR2CatchClause> = emptyList()
) : IR2Region {
    override fun render(brief: Boolean): String {
        val range = "0x${tryStartAddr.toString(16)}-0x${tryEndAddr.toString(16)}"
        val handler = "0x${handlerAddr.toString(16)}"
        val catches = if (catchClauses.isEmpty()) {
            ""
        } else {
            " catches=" + catchClauses.joinToString(",") { it.render() }
        }
        return "exception-region try=$range handler=$handler$catches"
    }
}

data class IR2ImplicitExceptionRegion(
    val kind: String,
    val exceptionType: String,
    val guardCondition: String,
    val handlerAddrs: List<Long>
) : IR2Region {
    override fun render(brief: Boolean): String {
        val handlers = handlerAddrs.joinToString(",") { "0x${it.toString(16)}" }
        return "implicit-exception $kind type=$exceptionType guard=$guardCondition handlers=$handlers"
    }
}

data class IR2RuntimeWrapperRegion(
    val kind: String,
    val markers: List<String>,
    val stmtCount: Int,
    val inlineCallees: List<String>
) : IR2Region {
    override fun render(brief: Boolean): String {
        val markerText = markers.joinToString(",")
        val calleeText = if (inlineCallees.isEmpty()) "" else " inline=${inlineCallees.joinToString(",")}" 
        return if (brief) {
            "runtime-wrapper $kind markers=$markerText stmts=$stmtCount$calleeText"
        } else {
            "runtime-wrapper $kind markers=$markerText stmt-count=$stmtCount$calleeText"
        }
    }
}