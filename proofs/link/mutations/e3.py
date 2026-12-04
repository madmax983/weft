# DESC: `spec_facts_ok` drops the rule that the checker invalidates below a mutable argument (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"    &&& forall|v: usize| v < gs.len() && #[trigger] spec_invalidates(d.instr, gs, cl, v) ==> d.gen@.contains(v)\n","")
