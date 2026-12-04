# DESC: `embed_errors` does not check that the checker invalidates below a mutable argument (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"                        if below(m, &gs[v]) && !holds(gen, v) {\n","                        if false && below(m, &gs[v]) && !holds(gen, v) {\n")
