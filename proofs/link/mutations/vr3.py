# DESC: vrules: the spec `s_inside_stated` lets a reference go down an unstable step.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'    ||| has_par(w, a) && 0 <= par(w, a) < a && s_inside_stated(w, par(w, a), d) && !s_unstable(w, a)','    ||| has_par(w, a) && 0 <= par(w, a) < a && s_inside_stated(w, par(w, a), d)')
