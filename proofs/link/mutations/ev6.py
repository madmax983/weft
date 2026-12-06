# DESC: Effects glue validation spec: a moved continuation can still be resumable at the node (no `moved` check; spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        &&& crate::flows_moves::spec_moved(f, v, n) ==> !blk.nodes[at.first as int].ann.k
""","")
