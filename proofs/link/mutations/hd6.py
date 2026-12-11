# DESC: Held: in a slot trace, a binding of a variable with a home does not store its value into the cell (`cell_next`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/held_link.rs"
sub(d,f,"""    &&& forall|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x) ==> cell_holds(c2, x, s2.vars, v)
""","")
