# DESC: W0801: a clause of a handler forwards its effect whatever effect the clause performs (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        if g < nh && ids_cp[k] == ids_h[g] {','        if g < nh {')
