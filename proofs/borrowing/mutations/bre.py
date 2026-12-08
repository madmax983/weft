# DESC: B1rc: after a borrow through a handle, the reference needs no group of the handle (`rc_node_ok`).
# EXPECT: 427 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "                0 <= j < cfg[n].succs.len() && #[trigger] ann[cfg[n].succs[j] as int].vars.contains_key(dst) ==> exists|\n                    q: Seq<Label>,\n                | q.len() > 0 && #[trigger] ann[cfg[n].succs[j] as int].vars[dst].contains(Group { root: h, path: q })",
    "                0 <= j < cfg[n].succs.len() && #[trigger] ann[cfg[n].succs[j] as int].vars.contains_key(dst) ==> true")
