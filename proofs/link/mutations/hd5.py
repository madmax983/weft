# DESC: Held: the exec check does not count a kill of another version with the home (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""            if kill[k] != held && home_is(homes, kill[k], x) {""","""            if false {""")
