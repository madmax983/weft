# DESC: `spec_bound_ok` drops the rule that `unb` holds at a node that ends a variable (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""    &&& forall|v: int, n: int|
        0 <= v < nv && 0 <= n < nn && #[trigger] spec_ends(b.nodes@[n], v as usize) && !(n == 0
            && b.params@.contains(v as usize)) ==> unb(v, n)
""","")
