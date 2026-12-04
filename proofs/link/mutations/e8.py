# DESC: `invalidated_at_m`: a free of `x` invalidates a variable only if each of its groups has the root `x`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/multi_link.rs"
sub(d,f,"        Instr::Free { x } => exists|p: Group| #[trigger] g[v].contains(p) && p.root == x,","        Instr::Free { x } => forall|p: Group| #[trigger] g[v].contains(p) ==> p.root == x,")
