# DESC: B1m: `sub_m` lets a successor state give a reference fewer possible groups.
# EXPECT: 202 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "b.vars.contains_key(v) && b.vars[v].subset_of(a.vars[v])",
    "b.vars.contains_key(v) && a.vars[v].subset_of(b.vars[v])")
