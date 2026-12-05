# DESC: B4+: `acc_group` has no source of `Read` (a read is not an access).
# EXPECT: 335 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/tasks_cfg.rs",
    "        Instr::Read { src, .. } => h == ss.vars[src],\n        Instr::Write { src, .. } => h == ss.vars[src],\n",
    "        Instr::Read { src, .. } => false,\n        Instr::Write { src, .. } => h == ss.vars[src],\n")
