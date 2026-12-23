# DESC: Certificates: `borrowing_cert` accepts a component with no body (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if bodies.len() == 0 || maps.len() != bodies.len() {""","""    if maps.len() != bodies.len() {""")
