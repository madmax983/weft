# DESC: B1+: a `Free` keeps its local in the checker state (`post_free` keeps `ss.locals`).
# EXPECT: 424 verified, 5 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "        locals: ss.locals.remove(x),\n        vars: Map::new(ss.vars.dom().filter(|v: Var| ss.vars[v].root != x), |v: Var| ss.vars[v]),",
    "        locals: ss.locals,\n        vars: Map::new(ss.vars.dom().filter(|v: Var| ss.vars[v].root != x), |v: Var| ss.vars[v]),")
