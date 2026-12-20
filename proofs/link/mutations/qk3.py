# DESC: Glue validation exec: `quiet` checks no variable of the facts that maps to a killed variable (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"                if (!holds_item(&d.kill, row[c]) || holds_item(&d.uses, row[c])) && !fact_valid_at(f, row[c], q) {\n                    return false;\n                }\n","")
