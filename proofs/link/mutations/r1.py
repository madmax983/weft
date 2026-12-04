# DESC: `spec_ret_node_ok` lets another node go into a `Ret` node (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""            &&& forall|m: int, j: int|
                0 <= m < nn && 0 <= j < b.nodes@[m].succs@.len() && #[trigger] b.nodes@[m].succs@[j] == n as usize
                    ==> m == call as int
""","")
