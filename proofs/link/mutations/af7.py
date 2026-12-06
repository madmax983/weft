# DESC: Effects glue validation, tokens: the state of a token does not look at moved (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        && !crate::flows::spec_rebound_at(f, v, n))
    &&& !crate::flows_moves::spec_moved(f, v, n)
}""","""        && !crate::flows::spec_rebound_at(f, v, n))
}""")
sub(d,f,"""                let tok = (uses || (lout && !rb)) && !moved;""","""                let tok = uses || (lout && !rb);""")
