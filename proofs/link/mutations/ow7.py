# DESC: Owner homes spec: `spec_named_of` does not need each pair with a home in `named`.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    &&& forall|i: int| 0 <= i < pairs.len() && (#[trigger] pairs[i]).1 is Some ==> spec_has_pair(named, pairs[i])
}""","""}""")
