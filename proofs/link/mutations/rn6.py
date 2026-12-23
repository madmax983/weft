# DESC: Renews: the effects glue validation asks for an `Acquire` of a live slot at each overwrite, also at a node of `renews_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        let ow = row_has(w.ow[v].as_slice(), n) && !row_has(w.rn[v].as_slice(), n);""","""        let ow = row_has(w.ow[v].as_slice(), n);""")
