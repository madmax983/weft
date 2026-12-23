# DESC: Renews: `moves_violations` takes the gen nodes of `moved` from `moved_at`, also at a node of `renews_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_moves.rs"
sub(d,f,"""    let (uam, s1, r1) = reached_uses(f, ss, &pred, &gm, &ub, &rb, rk);""","""    let (uam, s1, r1) = reached_uses(f, ss, &pred, &f.moved_at, &ub, &rb, rk);""")
