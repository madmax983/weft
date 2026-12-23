# DESC: Certificates: `borrowing_cert` has no `ir_same_verdict` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if !ir_same_verdict(&fc, &fp) {""","""    if false && !ir_same_verdict(&fc, &fp) {""")
