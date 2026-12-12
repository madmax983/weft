# DESC: Homes exec: a held reference that is not a parameter gets the root of its loads (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""                if p { Some(x) } else { None }""","""                Some(x)""")
