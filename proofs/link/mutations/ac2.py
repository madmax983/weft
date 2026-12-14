# DESC: IR stores: a `Write` counts as a call that can change the storage of a root (`spec_call_touches`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"        EmbedInstr::Write { .. } | EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } => false,\n        _ => crate::ir_held::spec_touches(b, n, x),","        EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } => false,\n        _ => crate::ir_held::spec_touches(b, n, x),")
sub(d,f,"        EmbedInstr::Write { .. } | EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } => false,\n        _ => crate::ir_held::touches(b, n, x),","        EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } => false,\n        _ => crate::ir_held::touches(b, n, x),")
