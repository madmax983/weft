# DESC: `target_ok` accepts a mutable target of a parameter with no row (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/summary_link.rs"
sub(d,f,"        Some(Src::Param(j)) => j < ps.len() && has_row(rows, j),","        Some(Src::Param(j)) => j < ps.len(),")
