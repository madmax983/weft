# DESC: `multi_nodes` drops the `performs_once_at` check: each perform of a `clause_multi` capability is a `multi` node (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_multi.rs"
sub(d,f,"""        if f.clause_multi[c] && !crate::eff_refine::has_pair(&f.performs_once_at, p, c) {""","""        if f.clause_multi[c] {""")
