# DESC: kept slots: a call drops the rule that a stop capability of the callee is one of the caller.
# EXPECT: 227 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, """            &&& forall|j: int|
                0 <= j < caps.len() && #[trigger] is_stop(prog.blocks[block].sig, j) ==> is_stop(sig, caps[j] as int)
""", "")
