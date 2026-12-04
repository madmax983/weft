# DESC: `spec_kinds_ok` drops the rule that a `MkClosure` gives the captured references of its closure value (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        EmbedInstr::MkClosure { clo, caps } => spec_is_clo(cl, clo) && spec_caps(cl, clo) == caps@,\n","        EmbedInstr::MkClosure { clo, caps } => spec_is_clo(cl, clo),\n")
sub(d,f,"        EmbedInstr::MkClosure { clo, caps } => is_clo(cl, *clo) && caps_are(cl, *clo, caps.as_slice()),\n","        EmbedInstr::MkClosure { clo, caps } => is_clo(cl, *clo),\n")
