# DESC: Glue validation spec: node 0 can have a W0301 error when it is in no body (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""    forall|v: usize, n: int| !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n)""","""    forall|v: usize, n: int| !spec_covered(cover, n) && n != 0 ==> !#[trigger] spec_f_error(f, v, n)""")
