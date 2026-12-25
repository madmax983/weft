# DESC: `spec_ret_node_ok` does not compare the group of the result of an `InvokeRet` with the group of the destination.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"EmbedInstr::InvokeRet { clo, arg, path, .. } => arg < spec_caps(b.clos@, clo).len() && spec_result_ok(","EmbedInstr::InvokeRet { clo, arg, path, .. } => true || spec_result_ok(")
