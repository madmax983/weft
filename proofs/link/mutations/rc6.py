# DESC: `ir_rc`: a move of a variable that the root of a borrowed handle owns is not a move of the handle (`spec_moves_handle`; spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"            && (#[trigger] rows.owner@[j]).1 == rows.moved_at@[i].0 && spec_held_place(rows, rc, rows.owner@[j].0)\n","            && (#[trigger] rows.owner@[j]).1 == rows.moved_at@[i].0 && false\n")
