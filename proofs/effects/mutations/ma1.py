# DESC: (c) drop the rule at `Consume` (a moved affine value can be used again: W0302, W0502).
# EXPECT: 184 verified, 4 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "        Instr::Consume { slot } => ss.lin.contains_key(slot),\n", "        Instr::Consume { slot } => true,\n")
