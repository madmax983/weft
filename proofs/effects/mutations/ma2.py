# DESC: (c) drop the rule at `Acquire` (a token can be acquired again while it is live).
# EXPECT: 200 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "        Instr::Acquire { slot, .. } => !ss.lin.contains_key(slot),\n", "        Instr::Acquire { slot, .. } => true,\n")
