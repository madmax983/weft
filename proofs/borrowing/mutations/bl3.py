# DESC: Load: B1m (`instr_ok_m`) accepts a load through a reference that is not valid.
# EXPECT: 356 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "        Instr::Load { src, .. } => ms.vars.contains_key(src),",
    "        Instr::Load { src, .. } => true,")
