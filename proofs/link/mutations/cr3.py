# DESC: R-LATE spec: `spec_reach` has no step along an edge, so `spec_late_ok` asks only for the start block (`kont_late.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/kont_late.rs"
sub(d,f,"""        spec_reach(succ, start, j, (n - 1) as nat) || exists|i: int, k: int|
            0 <= i < succ.len() && 0 <= k < succ[i].len() && succ[i][k] == j && spec_reach(
                succ,
                start,
                i,
                (n - 1) as nat,
            )""","""        spec_reach(succ, start, j, (n - 1) as nat)""")
