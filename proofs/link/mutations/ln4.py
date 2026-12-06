# DESC: Effects glue validation, tokens: a live reference into a `!Move` value does not hold it across a `multi` node (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    ||| crate::flows_multi::spec_live_out(f, v, n)
    ||| spec_ref_held(f, v, n)
    ||| spec_arg_held(f, v, n)""","""    ||| crate::flows_multi::spec_live_out(f, v, n)
    ||| spec_arg_held(f, v, n)""")
