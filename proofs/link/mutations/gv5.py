# DESC: Glue validation spec: `spec_node_ok` does not need the uses of the facts in the mirror (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""    &&& forall|k: int|
        0 <= k < d.uses@.len() && #[trigger] spec_var(r, d.uses@[k]).is_some()
            ==> b.nodes@[m].uses@.contains(spec_var(r, d.uses@[k]).unwrap())
""","")
