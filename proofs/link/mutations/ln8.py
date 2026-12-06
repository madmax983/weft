# DESC: Effects glue validation, linear values: the copy rule of a linear `once` value at a `multi` node is not a rule of the node (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    &&& forall|v: int| #[trigger] spec_lin_copy_ok(f, p, r, n, v)
}""","""}""")
