# DESC: Wildcard sets: `down_set` holds the groups at or above the group, not below it.
# EXPECT: 343 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "ISet::new(|h: Group| h.root == g.root && g.path.is_prefix_of(h.path))",
    "ISet::new(|h: Group| h.root == g.root && h.path.is_prefix_of(g.path))")
