# DESC: L5b exec: `first_escape` does not look at the value of the `handle` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_escape.rs"
sub(d,f,"""    let mut j = 0;""","""    let mut j = 1;""")
