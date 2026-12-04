# DESC: B1+: `instr_ok` accepts an `Alloc` of a local that exists.
# EXPECT: 225 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs",
    "Instr::Alloc { x } => !ss.locals.contains(x),",
    "Instr::Alloc { .. } => true,")
