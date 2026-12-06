# DESC: Glue inputs: `thm_glue_effects_all` takes a continuation of one map as a continuation of all maps (link spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/glue_link.rs"
sub(d,f,"""    forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_cont(rs[k], v)""","""    exists|k: int| 0 <= k < rs.len() && #[trigger] spec_cont(rs[k], v)""")
