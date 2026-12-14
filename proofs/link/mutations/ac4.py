# DESC: IR stores link: in an IR trace, a binding right after a call does not put its value into the cell (`ir_cell_next`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/stores_link.rs"
sub(d,f,"    &&& spec_store_at(b, st, n, x) || spec_after_call(b, n, x) ==> forall|v: usize|","    &&& spec_store_at(b, st, n, x) ==> forall|v: usize|")
