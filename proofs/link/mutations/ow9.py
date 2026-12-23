# DESC: Owner homes link: `owned_home` has no home for a new parameter of the glue (`spec_fresh_root`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/homes_link.rs"
sub(d,f,"""    ||| !spec_named(named, w) && spec_fresh_root(b, w, x)
""","")
