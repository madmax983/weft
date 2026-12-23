# DESC: Renews: the effects glue validation takes the gen nodes of `moved` of a continuation from `moved_at`, also at a node of `renews_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        if cont && !mg[v].is_empty() {
            let gen = crate::flows::mask_of(n, mg[v].as_slice());""","""        if cont && !mg[v].is_empty() {
            let gen = crate::flows::mask_of(n, mv[v].as_slice());""")
