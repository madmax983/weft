# DESC: kept slots: a handle drops the rule that a stop capability of the body is one of the site.
# EXPECT: 227 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& forall|j: int| 0 <= j < ss.env.len() && #[trigger] is_stop(prog.blocks[body].sig, j) ==> is_stop(sig, j)\n", "")
