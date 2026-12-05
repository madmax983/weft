# DESC: Rule 4: `spec_is_own` and `inv_group` also skip a captured reference that is the reference itself (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"    k < spec_explicit(i) && own == Some(spec_eff_args(i, cl)[k].0)\n","    own == Some(spec_eff_args(i, cl)[k].0)\n")
sub(d,f,"        let mine = k < nexp && own == Some(eff[k].0);\n","        let mine = own == Some(eff[k].0);\n")
