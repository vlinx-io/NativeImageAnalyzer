grammar Statement;

// 运算符号
XOR: '^';
MUL: '*';
DIV: '/';
ADD: '+';
SUB: '-';
AND: '&';
OR: '|';
NOT: '!';
SHL: '<<';
SHR: '>>';
GT: '>';
LT: '<';
GTE: '>=';
LTE: '<=';
EQUAL: '==';
NOT_EQUAL: '!=';

// 常规数值
HEX: '#'? '0x'[0-9a-fA-F]+;
FLOAT: '#'? DIGIT+ '.' DIGIT*
    | '#'? '.' DIGIT+
    ;
INT: '#'? [0-9]+;
STRING: '"' (ESC|.)*? '"' ;

// 寄存器
REGISTER
    : 'r'[a-d]'x'
    | 'e'[a-d]'x'
    | 'r'[8-9]
    | 'r'[8-9]'d'
    | 'r1'[0-5]
    | 'r1'[0-5]'d'
    | 'xmm'[0-9]
    | 'xmm1'[0-5]
    | 'rdi'
    | 'edi'
    | 'rsi'
    | 'esi'
    | 'rbp'
    | 'rsp'
    | 'rip'
    | 'eip'
    | 'ebp'
    | 'x'[0-9]
    | 'x'[1-2][0-9]
    | 'x30'
    | 'w'[0-9]
    | 'w'[1-2][0-9]
    | 'w30'
    | 'sp'
    | 'xzr'
    | 'wzr'
    ;

// 特殊变量
BIAS_VAR: 'bias_ignore';
TLAB_VAR: 'tlab_'(HEX|INT) | 'tlab_ignore' | 'tlab_end_ignore';
SP_VAR: 'sp_'(HEX|INT);
RET_VALUE: 'ret_'(HEX|INT);
UNRESOLVED_INSTANCE: 'unresolved@[[' (']' ~[\]] | ~[\]])+ ']]';

// 其他都归结到ID
ID: [a-zA-Z] ( [a-zA-Z0-9.$_;<>] | '[' | ']' )* ;

// 忽略字符
WS: [ \r\n\t]+ -> skip ;

fragment DIGIT : [0-9] ;
fragment ESC : '\\"' | '\\\\' ;

number: HEX | FLOAT | INT | '-'INT | '-'FLOAT;
className: ID('.'ID)*;
instance:   (className|descriptorClassName|descriptorArray)'@'addr;
addr: HEX;
descriptorClassName: 'L'ID('/'ID)*';';
descriptorArray: '['+(descriptorClassName|className|ID);
classInstance: 'Class' '{' (className|descriptorArray) '}_'INT;

operand:  number | instance | classInstance |descriptorArray |RET_VALUE |STRING |TLAB_VAR | SP_VAR | BIAS_VAR | UNRESOLVED_INSTANCE | ID;

stmts: stmt+;

stmt
    : assign    # AssignStmt
    | retAssign # RetAssignStmt
    | if        # IfStmt
    | while     # WhileStmt
    | invoke    # InvokeStmt
    | expr      # Expressionx
    | 'else'    # Else
    | '{'       # LBRACKET
    | '}'       # RBRACKET
    ;

//  有别名的就是别名变化，没有别名的就是子元素
expr
   : variable                                 # TheVariable
   | operand                                  # TheOperand
   | NOT expr                                                     # LogicNot
   | '(' expr ')'                             # Parentheses
   | left=expr operator=XOR right=expr                   # Xor
   | left=expr operator=(MUL|DIV) right=expr             # MultiOrDiv
   | left=expr operator=(AND|OR)  right=expr             # LogicAndOrOr
   | left=expr operator=(SHL|SHR) right=expr                      # Shift
   | left=expr operator=(ADD|SUB) right=expr             # AddOrSub
   | left=expr operator=EQUAL right=expr                          # Equality
   | left=expr operator=(GT|LT|GTE|LTE|NOT_EQUAL) right=expr                # Inequality
   ;

variable: 'var@[' expr ']' |  REGISTER ;
invoke: ID '(' arguments ')';
arguments: expr (','expr)*;

assign: variable '=' value;
retAssign: RET_VALUE '=' value;
value: (expr | invoke);
if: 'if' '(' condition ')';
while: 'while' '(' condition ')';
condition: expr;