# DESC: IR stores link: in an IR trace, a cell with no store and no change of its root does not keep its value (`ir_cell_next`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/stores_link.rs"
sub(d,f,"""    &&& !spec_store_at(b, st, n, x) && !spec_touches(b, n, x) ==> same_cell(c, c2, x)
""","")
