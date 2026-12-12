# DESC: `ir_rc`: `rc_moves_ok` does not look at the moved variables (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"                if w == v && !free_place(rows, b.as_slice(), rt) && (","                if w == v && rt >= rows.places.len() && (")
