# DESC: B1m: a call kills a reference only if a mutable argument kills each of its possible groups (`killed_m`).
# EXPECT: 353 verified, 4 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && gset.contains(g) && strict_child(g, m)\n}",
    "0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && gset.contains(g) && strict_child(g, m)\n        && forall|h: Group| #[trigger] gset.contains(h) ==> strict_child(h, m)\n}")
