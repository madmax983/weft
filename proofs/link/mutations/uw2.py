# DESC: W0602: `spec_abort_live` without `!unwound_at(V, P)` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"""    &&& !spec_ends_linear(f, v, p)
    &&& !crate::flows::spec_has(f.unwound_at@, v, p)
    &&& !spec_has_on_abort(f, v)""","""    &&& !spec_ends_linear(f, v, p)
    &&& !spec_has_on_abort(f, v)""")
