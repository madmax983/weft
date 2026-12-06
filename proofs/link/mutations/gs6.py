# DESC: Glue inputs: `spec_ir_same` compares the W0301 verdict of variable 0 only (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""    forall|v: usize| #![trigger spec_ir_any(a, v)] #![trigger spec_ir_any(b, v)] spec_ir_any(a, v) == spec_ir_any(b, v)
}""","""    forall|v: usize| #![trigger spec_ir_any(a, v)] #![trigger spec_ir_any(b, v)] v == 0 ==> spec_ir_any(a, v) == spec_ir_any(b, v)
}""")
