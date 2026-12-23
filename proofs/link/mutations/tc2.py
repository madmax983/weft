# DESC: Certificates: `borrow_one` gives `Proved` when `ir_rest` fails (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    if !rest {
        return (BorrowVerdict::Rest, Vec::new(), Vec::new());""","""    if false && !rest {
        return (BorrowVerdict::Rest, Vec::new(), Vec::new());""")
