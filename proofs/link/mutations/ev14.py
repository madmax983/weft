# DESC: Effects glue validation spec: a node in no body can have an `abort_unhandled` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    &&& !crate::flows_linear::spec_abort_unhandled(f, v, n)
    &&& !crate::flows_moves::spec_use_after_move(f, v, n)""","""    &&& !crate::flows_moves::spec_use_after_move(f, v, n)""")
