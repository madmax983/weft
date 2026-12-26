# DESC: Model: `sub_m` and `sub_w` let a successor state give a reference fewer possible groups (the subset in the wrong direction).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/borrowing/src/multi.rs"
sub(d,f,"b.vars.contains_key(v) && b.vars[v].subset_of(a.vars[v])","b.vars.contains_key(v) && a.vars[v].subset_of(b.vars[v])", 2)
