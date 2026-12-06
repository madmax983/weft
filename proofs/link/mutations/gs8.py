# DESC: Glue inputs: `spec_eff_cover` lets a node be covered with no map of a body (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""    &&& forall|n: int| 0 <= n < len ==> (#[trigger] cover[n] <==> spec_some_eff_maps(rs, n))""","""    &&& forall|n: int| 0 <= n < len ==> (spec_some_eff_maps(rs, n) ==> #[trigger] cover[n])""")
