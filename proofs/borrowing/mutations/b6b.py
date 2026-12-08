# DESC: Gap 4: `modular_soundness` without `no_garbage` (a callee can adopt an allocation with no owner).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/modular.rs", "    &&& no_garbage(trace[0])\n", "")
sub(d, "src/modular.rs", "        inv(trace[0], ss0),\n        no_garbage(trace[0]),\n        params_live(trace[0], ps),", "        inv(trace[0], ss0),\n        params_live(trace[0], ps),")
