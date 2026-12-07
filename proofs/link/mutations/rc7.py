# DESC: `ir_rc`: `rc_moves_ok` does not look at the moved variables (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"            if v >= held.len() || held[v] {\n","            if v >= held.len() {\n")
