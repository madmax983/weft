# DESC: L2-clo: a `Free` does not invalidate a closure value with a captured group of its root (`grp_invalidated_at`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/clo_link.rs"
sub(d,f,"    exists|j: int| 0 <= j < cg[c].len() && #[trigger] grp_invalidated_at(i, g, cg, cg[c][j].0)\n","    !(i is Free) && exists|j: int| 0 <= j < cg[c].len() && #[trigger] grp_invalidated_at(i, g, cg, cg[c][j].0)\n")
