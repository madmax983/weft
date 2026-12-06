# DESC: Glue validation: the check of the nodes in no body does not look at the fixpoint of a use (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""            if out[x] {
                return false;
            }
""","""            let _ = out;
""")
