# DESC: B1m: a `Free` keeps a reference if one of its possible groups has another root (`post_free_m`).
# EXPECT: 345 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "ms.vars.dom().filter(|v: Var| forall|g: Group| #[trigger] ms.vars[v].contains(g) ==> g.root != x),",
    "ms.vars.dom().filter(|v: Var| exists|g: Group| #[trigger] ms.vars[v].contains(g) && g.root != x),")
