# DESC: `call_main` leaves out the part `muts` (spec and exec): `lemma_call_kills` fails.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/factgen.rs"
sub(d,f,"    back + changed + ret_changed\n","    back + ret_changed\n")
sub(d,f,"    push_all(&mut mutates, e.changed.as_slice());\n","")
