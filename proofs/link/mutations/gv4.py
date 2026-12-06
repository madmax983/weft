# DESC: Glue validation spec: a variable with no mirror variable can have a `gen` fact in the body (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"            None => !spec_used_here(f, r, d.gen@[k]),\n","            None => true,\n")
sub(d,f,"                    None => !spec_used_here(*f, *r, d.gen@[k2]),\n","                    None => true,\n")
sub(d,f,"""            None => {
                if v < used.len() && used[v] {
                    return false;
                }
            },""","""            None => {},""")
