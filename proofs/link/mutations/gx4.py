# DESC: W0702: `effect_rules` checks the performs against the standard effects, not the stated row (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        let o = row_outside(&ids_decl, &ids_esc);','        let o = row_outside(&ids_std, &ids_esc);')
