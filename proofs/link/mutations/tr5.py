# DESC: `spec_no_cell` lets an `InvokeRet` borrow through an `Rc` handle (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"        EmbedInstr::InvokeRet { clo, .. } => spec_args_no_cell(b, rc, crate::ir_embed::spec_caps(b.clos@, clo)),","        EmbedInstr::InvokeRet { .. } => true,")
sub(d,f,"        EmbedInstr::InvokeRet { clo, .. } => {\n            let caps = caps_of(b.clos.as_slice(), *clo);\n            args_no_cell(b, rc, caps.as_slice())\n        },","        EmbedInstr::InvokeRet { .. } => true,")
