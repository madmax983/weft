# DESC: Glue validation spec: `spec_refines` lets an edge from a node outside the body that is not inert go into the body (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""    &&& forall|k: int|
        0 <= k < d.succs@.len() && !spec_mapped(r, p) && spec_mapped(r, #[trigger] d.succs@[k] as int)
            ==> r.inert@[p]
""","")
sub(d,f,"""            if !inside && q < nn && r.node_of[q].is_some() && !inert {
                return false;
            }
""","")
sub(d,f,"""                forall|k2: int|
                    0 <= k2 < k && !inside && spec_mapped(*r, #[trigger] s@[k2] as int) ==> inert,
""","")
