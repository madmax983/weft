# DESC: Effects glue validation: the check does not compare the `on abort` flag of a live value in a slot with its type (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""                        Some(x) => {
                            if x != oa {
                                return false;
                            }
                        },""","""                        Some(_) => {},""")
