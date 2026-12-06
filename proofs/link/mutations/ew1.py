# DESC: Effects certificate, W0302, W0502 and W0503: `eff_moves` does not look at `live_across_multi` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    let b = none_mapped(m.live_across_multi.as_slice(), r);""","""    let b = true;""")
