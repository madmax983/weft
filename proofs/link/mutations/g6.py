# DESC: Spec only: `moved` and `unset` go on after a node that rebinds the variable.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_moves.rs"
sub(d,f,"        s.contains(p) && !crate::flows::spec_rebound_at(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)\n            ==> s.contains(q)","        s.contains(p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)\n            ==> s.contains(q)", 2)
