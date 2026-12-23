# DESC: Certificates: `effects_cert` gives `Proved` with no `eff_moves_rest` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""                        } else if !eff_moves_rest(&fc, &mm, map) {""","""                        } else if false && !eff_moves_rest(&fc, &mm, map) {""")
