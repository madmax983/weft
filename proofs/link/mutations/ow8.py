# DESC: Owner homes spec: `spec_owner_row` does not compare the variable of the row.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    &&& rows.owner@[i].1 == v
""","")
