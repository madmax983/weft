# DESC: Load: the check (`instr_ok`) accepts a load through a reference that is not valid.
# EXPECT: 424 verified, 5 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "        Instr::Load { src, .. } => ss.vars.contains_key(src),",
    "        Instr::Load { src, .. } => true,")
