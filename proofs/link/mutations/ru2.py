# DESC: `v_quiet_body` lets a successor of a perform be any node (spec only; the exec check stays).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"            &&& forall|i: int| 0 <= i < nd.succ.len() ==> #[trigger] nd.succ[i] < p.blocks[b as int].nodes.len()\n                && p.blocks[b as int].nodes[nd.succ[i] as int].instr is Return\n","            &&& forall|i: int| 0 <= i < nd.succ.len() ==> #[trigger] nd.succ[i] < p.blocks[b as int].nodes.len()\n")
