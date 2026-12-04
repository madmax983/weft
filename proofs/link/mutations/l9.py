# DESC: a `Free` invalidates no variable (`invalidated_at`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/dataflow_link.rs"
sub(d,f,"        Instr::Free { x } => g[v].root == x,","        Instr::Free { .. } => false,")
