# DESC: Spec only: `s_invalidated_at` drops rule 3 (a moved part invalidates each overlapping reference).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/w0301.rs"
sub(d,f,"        s_rule1(w, r, p, path) || s_rule2(w, r, p, path) || s_rule3(w, r, p, path) || s_rule4(","        s_rule1(w, r, p, path) || s_rule2(w, r, p, path) || false || s_rule4(")
