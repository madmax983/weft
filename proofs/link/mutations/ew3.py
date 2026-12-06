# DESC: Effects certificate spec: a node in no body can have a `live_across_multi` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    &&& !crate::flows_moves::spec_use_after_move(f, v, n)
    &&& !crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// At each node in no body""","""    &&& !crate::flows_moves::spec_use_after_move(f, v, n)
}

/// At each node in no body""")
