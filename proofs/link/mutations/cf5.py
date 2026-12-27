# DESC: B2+ spec and exec: an `InvokeRet` can run a wide closure value (`spec_kinds_ok`, `kinds_ok`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"EmbedInstr::InvokeRet { clo, .. } => spec_is_clo(cl, clo) && !spec_is_wide(wd, clo),",
    "EmbedInstr::InvokeRet { clo, .. } => spec_is_clo(cl, clo),")
sub(d,f,"EmbedInstr::InvokeRet { clo, .. } => is_clo(cl, *clo) && !is_wide(wd, *clo),",
    "EmbedInstr::InvokeRet { clo, .. } => is_clo(cl, *clo),")
