# DESC: `multi_violations` drops `once_var(V) :- immovable(V)` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_multi.rs"
sub(d,f,"let once = f.once[v] || f.immovable[v];","let once = f.once[v];")
