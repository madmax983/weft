# DESC: Spec only: the first rule of `abort_unhandled` drops `!spared_at`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"    &&& !crate::flows::spec_spared_at(f, v, p)\n","")
