# DESC: Glue inputs: `ir_marks` finds no W0301 error of a variable (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""        let bad = if has_gen[v] {""","""        let bad = if false {""")
