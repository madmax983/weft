# DESC: Wide closure values: a `CopyClo` can copy a wide closure value into one that is not wide (`wide_ok`).
# EXPECT: 458 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "        Instr::CopyClo { cdst, csrc } => !w.contains(cdst) ==> !w.contains(csrc),",
    "        Instr::CopyClo { cdst, csrc } => true,")
