# DESC: `embed_errors` does not check that the checker invalidates below a mutable argument (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"                        if sets_below(m, gs[v].as_slice()) && !holds(gen, v) {\n","                        if false && sets_below(m, gs[v].as_slice()) && !holds(gen, v) {\n")
