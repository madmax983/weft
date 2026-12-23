# DESC: Certificates: `borrow_one` has no `rc_moves_ok` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if !rc_moves_ok(b, rows, map, &one.rc) {""","""    if false && !rc_moves_ok(b, rows, map, &one.rc) {""")
