# DESC: Spec only: `spec_term_ok` lets a cleanup block end with any terminator (no V3).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_wf.rs"
sub(d,f,"        TermClass::Other => !blk.cleanup && !is_exit,\n","        TermClass::Other => !is_exit,\n")
