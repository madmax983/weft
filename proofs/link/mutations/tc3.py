# DESC: Certificates: `borrowing_cert` checks the gen sets only before the prune step (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if !gens_exact(&sc, &fc) || !gens_exact(&sp, &fp) {""","""    if !gens_exact(&sc, &fc) {""")
