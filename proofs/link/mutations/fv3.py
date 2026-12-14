# DESC: IR refinement, late kills: the exec check of quiet nodes accepts a kill that the facts do not make when the variable is invalid at q.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""&& !fact_valid_at(f, row[c], q) {""","""&& fact_valid_at(f, row[c], q) {""")
