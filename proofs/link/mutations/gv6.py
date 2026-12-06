# DESC: Glue validation spec: an inert node can invalidate a variable that the body uses (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""    &&& forall|k: int|
        0 <= k < d.gen@.len() && r.inert@[p] ==> !spec_used_here(f, r, #[trigger] d.gen@[k])
""","")
sub(d,f,"""                if g[k] < used.len() && used[g[k]] {
                    return false;
                }
""","")
sub(d,f,"""                    forall|k2: int| 0 <= k2 < k ==> !spec_used_here(*f, *r, #[trigger] g@[k2]),
""","")
