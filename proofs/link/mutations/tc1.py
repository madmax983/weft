# DESC: Certificates: `borrow_one` gives `Proved` with no `via_ok` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if !via_ok(b, rows, map, one.stores.as_slice()) {""","""    if false && !via_ok(b, rows, map, one.stores.as_slice()) {""")
