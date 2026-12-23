# DESC: `multi_at` takes a `performs_once_at` row of any capability at the node (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_multi.rs"
sub(d,f,"""    crate::flows::spec_flag(f.clause_multi@, c) && !crate::flows::spec_has(f.performs_once_at@, p, c)""","""    crate::flows::spec_flag(f.clause_multi@, c) && !(exists|c2: int| crate::flows::spec_has(f.performs_once_at@, p, c2))""")
sub(d,f,"""        if f.clause_multi[c] && !crate::eff_refine::has_pair(&f.performs_once_at, p, c) {""","""        if f.clause_multi[c] && f.performs_once_at.len() == 0 {""")
