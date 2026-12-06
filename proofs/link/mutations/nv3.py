# DESC: B2+: `cuses` says that `JoinClo` uses no closure value (`clo_link.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/clo_link.rs"
sub(d,f,"""        Instr::JoinClo { cs, .. } => clo_arg(cs, c),
""","")
