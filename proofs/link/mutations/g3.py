# DESC: The frees of a move do not check `part_moved_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"            !part_moved(w, mp, owned, v, p)\n","            true\n")
