# DESC: B1+: a `Free` kills no reference (`post_free` keeps `ss.vars`).
# EXPECT: 343 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "vars: Map::new(ss.vars.dom().filter(|v: Var| ss.vars[v].root != x), |v: Var| ss.vars[v]),",
    "vars: ss.vars,")
