# DESC: `call_main` drops the places of a result that the callee lends from `lends_mut` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/factgen.rs"
sub(d,f,"let mut lends = copy_all(e.ret_lent.as_slice());","let mut lends: Vec<P> = Vec::new();")
