# DESC: B1rc: a call with a result can give a handle a new value (no `no_cell_mut` in `plain_node_ok`).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "    &&& has_ret(i) ==> no_cell_mut(hg, eff_sets(ms, i))\n}",
    "}")
