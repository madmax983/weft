# DESC: Glue validation: `refines` does not check the kills of the mirror against the kills of the facts (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"                if !holds_item(&d.kill, row[a]) {\n                    return false;\n                }\n","")
