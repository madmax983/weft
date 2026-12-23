# DESC: Certificates: `borrow_one` gives no homes with `Proved` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/cert.rs"
sub(d,f,"""    (BorrowVerdict::Proved, homes, named)""","""    (BorrowVerdict::Proved, Vec::new(), named)""")
