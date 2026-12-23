# DESC: Certificates: `borrow_one` has no `held_ok` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if !held_ok(b, homes.as_slice()) {""","""    if false && !held_ok(b, homes.as_slice()) {""")
