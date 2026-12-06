# DESC: Effects glue validation: the check of the nodes in no body does not look at `abort_unhandled` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    let aborts = all_covered(l.abort_unhandled.as_slice(), cover);""","""    let aborts = true;""")
