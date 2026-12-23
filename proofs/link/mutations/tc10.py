# DESC: Certificates: `effects_cert` gives `Proved` when `eff_rest` fails (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""                        } else if !rest {""","""                        } else if false && !rest {""")
