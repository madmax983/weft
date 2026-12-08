# DESC: B4+: `spawn_kill` without the filter (the spawn is not a mutation of the child writes).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/tasks_cfg.rs",
    "            annp[#[trigger] cp[n].succs[j] as int],\n            filt(post(annp[n], cp[n].instr), wc),\n        )",
    "            annp[#[trigger] cp[n].succs[j] as int],\n            post(annp[n], cp[n].instr),\n        )")
