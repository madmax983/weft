# DESC: `set_invalidated_at`: an instruction invalidates a reference only if it invalidates each of its possible groups.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/multi_link.rs"
sub(d,f,"    exists|p: Group| #[trigger] s.contains(p) && grp_invalidated_at_m(i, g, cg, own, p)\n","    forall|p: Group| #[trigger] s.contains(p) ==> grp_invalidated_at_m(i, g, cg, own, p)\n")
