# DESC: L2-clo: an `Invoke` passes no captured groups (`call_sgroups`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/clo_link.rs"
sub(d,f,"        Instr::Invoke { clo, args, .. } => sarg_groups(g, args) + cg[clo],\n","        Instr::Invoke { clo, args, .. } => sarg_groups(g, args),\n")
