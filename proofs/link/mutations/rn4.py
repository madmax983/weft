# DESC: Renews: `spec_overwrite_at` without `!renews_at(V, P)` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"""    crate::flows::spec_has(f.overwrites@, v, p) && !crate::flows::spec_has(f.renews_at@, v, p)""","""    crate::flows::spec_has(f.overwrites@, v, p)""")
