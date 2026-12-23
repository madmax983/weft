# DESC: `multi_at` drops `!performs_once_at(P, Cap)` (spec and exec): the rule of before.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_multi.rs"
sub(d,f,"""    crate::flows::spec_flag(f.clause_multi@, c) && !crate::flows::spec_has(f.performs_once_at@, p, c)""","""    crate::flows::spec_flag(f.clause_multi@, c)""")
sub(d,f,"""        if f.clause_multi[c] && !crate::eff_refine::has_pair(&f.performs_once_at, p, c) {""","""        if f.clause_multi[c] {""")
