# DESC: Spec only: `live_in` follows `live_out` also at a node that rebinds the variable.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_multi.rs"
sub(d,f,"    &&& forall|p: int| #[trigger] so.contains(p) && !crate::flows::spec_rebound_at(f, v, p) ==> si.contains(p)","    &&& forall|p: int| #[trigger] so.contains(p) ==> si.contains(p)")
