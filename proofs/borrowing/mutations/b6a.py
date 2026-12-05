# DESC: Gap 4: `mut_ok` accepts a `Write` through any reference (no mutable origin).
# EXPECT: 336 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/modular.rs",
    "        Instr::Write { src, .. } => mut_src(ps, o.own, org_of(o, src)),",
    "        Instr::Write { src, .. } => true,")
