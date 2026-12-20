# DESC: `kept_abortable` accepts a live value with no `on abort` in a slot that is not kept (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"        if eq_opt(lin[s], Some(false)) && !kept {\n","        if false && eq_opt(lin[s], Some(false)) && !kept {\n")
