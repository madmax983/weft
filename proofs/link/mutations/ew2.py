# DESC: Effects certificate: the check of the nodes in no body does not look at `live_across_multi` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    let multi = all_covered(m.live_across_multi.as_slice(), cover);""","""    let multi = true;""")
