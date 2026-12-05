# DESC: L5b spec and exec: the walk of `resolve_chain` goes on past a captured capability.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_sites.rs"
sub(d,f,"""            None => Seq::empty(),
            Some(h) => seq![h] + spec_resolve(c, i + 1),""","""            None => spec_resolve(c, i + 1),
            Some(h) => seq![h] + spec_resolve(c, i + 1),""")
sub(d,f,"""                    assert(out@ + Seq::<u64>::empty() =~= out@);
                    return out;
                },""","""                },""")
