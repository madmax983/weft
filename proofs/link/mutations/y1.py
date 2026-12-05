# DESC: L5b exec: `resolve_chain` does not stop at an environment that adds the effect with no handler (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_sites.rs"
sub(d,f,"""                    assert(out@ + Seq::<u64>::empty() =~= out@);
                    return out;
                },""","""                },""")
