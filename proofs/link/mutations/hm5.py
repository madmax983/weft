# DESC: Homes spec: `spec_fresh_root` does not need each load of the parameter to have a source with the root.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    &&& forall|n: int, src: usize| #[trigger] spec_load_of(b, n, v, src) ==> spec_one_root(b, src, x)
}""","""}""")
