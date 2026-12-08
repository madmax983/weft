# DESC: Gap 4: `mut_ok` accepts a `Free` of any local (also a local of the caller).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/modular.rs",
    "        Instr::Free { x } => o.own.contains(x),\n        _ => true,",
    "        Instr::Free { x } => true,\n        _ => true,")
