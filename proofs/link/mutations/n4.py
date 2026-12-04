# DESC: `tfacts_ok` does not ask that `mutates_at` covers the parent writes (link only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/tasks_link.rs"
sub(d,f,"    &&& forall|n: int, g: Group|\n        0 <= n < cp.len() && #[trigger] mut_group(annp[n], cp[n].instr, g) ==> has_place(muts[n], pl, g)\n","")
