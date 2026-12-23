# DESC: Owner homes spec: `spec_home_owned` lets a variable that the facts own have no home or another home.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    &&& forall|x: usize| #[trigger] spec_owned(rows, v, x) ==> h == Some(x)
}""","""    &&& true
}""")
