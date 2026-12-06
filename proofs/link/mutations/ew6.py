# DESC: Effects certificate, W0302 and W0502: `spec_moves_ok` and `eff_moves` do not look at `use_after_move` (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    &&& !crate::flows_moves::spec_use_after_move(f, v, n)
    &&& !crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// At each node of the body""","""    &&& !crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// At each node of the body""")
sub(d,f,"""    let a = none_mapped(m.use_after_move.as_slice(), r);""","""    let a = true;""")
sub(d,f,"""        if !a {
            let (v, n) = choose|v: int, n: int| #[trigger] crate::flows::spec_has(m.use_after_move@, v, n) && spec_eff_mapped(*r, n);
            assert(!spec_moves_ok(f, v, n));
        }""","")
sub(d,f,"""                assert(!crate::flows::spec_has(m.use_after_move@, v, n));
                assert(!crate::flows::spec_has(m.live_across_multi@, v, n));
            }
        }""","""                assert(!crate::flows::spec_has(m.live_across_multi@, v, n));
            }
        }""")
