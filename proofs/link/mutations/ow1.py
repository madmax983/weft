# DESC: Owner homes exec: `home_owned` accepts an owner row of another root than the home (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""            let same = if let Some(y) = h {
                y == x""","""            let same = if let Some(y) = h {
                true""")
