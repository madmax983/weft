# DESC: Homes exec: a load whose source has no one root keeps the root of the loads before it (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""                        Some(y) => if y == x { Some(Some(x)) } else { Some(None) },
                        None => Some(None),
                    },
                };
                proof {""","""                        Some(y) => if y == x { Some(Some(x)) } else { Some(None) },
                        None => Some(Some(x)),
                    },
                };
                proof {""")
