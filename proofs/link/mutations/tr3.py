# DESC: `spec_ret_node_ok` does not check the anchor of an `InvokeRet`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        EmbedInstr::InvokeRet { clo, arg, up, .. } => spec_anchor_caps(spec_caps(b.clos@, clo), arg, up, b.groups@),","        EmbedInstr::InvokeRet { .. } => true,")
