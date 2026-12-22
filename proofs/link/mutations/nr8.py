# DESC: `near_clauses` (exec): a clause need not start with `resume`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"            EffInstr::Resume => {},\n            _ => {\n                return false;\n            },","            _ => {},")
