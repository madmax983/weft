# DESC: B4+: `pstep` without the join wait (a join node does not wait for the child).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/tasks_cfg.rs",
    "    &&& n < cp.len()\n    &&& jn[n as int] ==> !running(cc, ts)\n",
    "    &&& n < cp.len()\n")
