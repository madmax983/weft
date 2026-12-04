# DESC: B4+: `acc_group` has no source of `Read` (a read is not an access).
# EXPECT: 212 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/tasks_cfg.rs",
    "        Instr::Read { src, .. } => h == ss.vars[src],\n        Instr::Write { src, .. } => h == ss.vars[src],\n        Instr::Call { args, .. } => exists|k: int|\n            0 <= k < args.len() && h == #[trigger] arg_groups(ss, args)[k].0,\n        Instr::MkClosure",
    "        Instr::Read { src, .. } => false,\n        Instr::Write { src, .. } => h == ss.vars[src],\n        Instr::Call { args, .. } => exists|k: int|\n            0 <= k < args.len() && h == #[trigger] arg_groups(ss, args)[k].0,\n        Instr::MkClosure")
