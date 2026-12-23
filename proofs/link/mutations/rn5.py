# DESC: Renews: the effects glue validation asks for no `Acquire` of a live slot at a node of `renews_at` (spec and exec), with the rule `overwritten` of before (no `!renews_at`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"""    crate::flows::spec_has(f.overwrites@, v, p) && !crate::flows::spec_has(f.renews_at@, v, p)""","""    crate::flows::spec_has(f.overwrites@, v, p)""")
sub(d,f,"""    let og = minus(&f.overwrites, &f.renews_at);""","""    let og = minus(&f.overwrites, &Vec::new());""")
f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            &&& crate::flows::spec_rebound_at(f, v, n) || crate::flows_linear::spec_overwrite_at(f, v, n) ==> spec_acquire_kept(""","""            &&& crate::flows::spec_rebound_at(f, v, n) || (crate::flows::spec_has(f.overwrites@, v, n) && !crate::flows::spec_has(f.renews_at@, v, n)) ==> spec_acquire_kept(""")
sub(d,f,"""    &&& !crate::flows_linear::spec_overwrite_at(f, v, n)
    &&& !(crate::flows::spec_flag""","""    &&& !(crate::flows::spec_has(f.overwrites@, v, n) && !crate::flows::spec_has(f.renews_at@, v, n))
    &&& !(crate::flows::spec_flag""")
sub(d,f,"""            assert(ow == crate::flows_linear::spec_overwrite_at(f, vi, n as int));""","""            assert(ow == (crate::flows::spec_has(f.overwrites@, vi, n as int) && !crate::flows::spec_has(f.renews_at@, vi, n as int)));""")
