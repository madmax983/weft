# DESC: B1 joins: `sub_state` does not compare the locals, so the two sides of a join can have different locals.
# EXPECT: 427 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/cfg.rs",
    "    &&& a.locals == b.locals\n    &&& a.vars.submap_of(b.vars)\n",
    "    &&& a.vars.submap_of(b.vars)\n")
