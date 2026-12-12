# DESC: Homes spec: `spec_homes_of` does not give a mirror variable the home of its pairs.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    &&& forall|i: int| 0 <= i < pairs.len() ==> #[trigger] pairs[i].0 < homes.len() && homes[pairs[i].0 as int] == pairs[i].1
""","""    &&& forall|i: int| 0 <= i < pairs.len() ==> #[trigger] pairs[i].0 < homes.len()
""")
