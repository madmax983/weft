# DESC: Glue inputs: `spec_gens_exact` lets the facts leave out a gen fact of the spec (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""        0 <= n < f.nodes@.len() ==> (#[trigger] f.nodes@[n].gen@.contains(v) <==> crate::w0301::s_invalidated_at(""","""        0 <= n < f.nodes@.len() ==> (#[trigger] f.nodes@[n].gen@.contains(v) ==> crate::w0301::s_invalidated_at(""")
