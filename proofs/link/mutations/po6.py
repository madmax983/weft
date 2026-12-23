# DESC: `flow_facts` gives no rows of `performs_once_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,"""                performs_once_at: copy_of(&r.performs_once_at),""","""                performs_once_at: Vec::new(),""")
