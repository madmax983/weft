# DESC: Load: B4+ (`acc_group`) does not count a load as an access of the group of `src`.
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/tasks_cfg.rs",
    "        Instr::Load { src, .. } => h == ss.vars[src],\n",
    "")
