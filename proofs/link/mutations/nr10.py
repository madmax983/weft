# DESC: `e_targets`: an edge to node 0 of a block that starts with `resume` goes to pc 1, after the `resume` (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/eff_link.rs"
sub(d,f,"nd.succ.map_values(|m: nat| if m == 0 && v_resume_first(b) { 0nat } else { (2 * m + 1) as nat })","nd.succ.map_values(|m: nat| (2 * m + 1) as nat)")
