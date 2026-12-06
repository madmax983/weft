# DESC: Effects glue validation, tokens: the copy point of a `once` token has the slot live exactly when the value is live after the node, with no reference or argument into it (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            s as nat,
            spec_held(f, v, n),
        )""","""            s as nat,
            crate::flows_multi::spec_live_out(f, v, n),
        )""")
sub(d,f,"""                    let held = lout || has_pair(lam, v, n);""","""                    let held = lout;""")
