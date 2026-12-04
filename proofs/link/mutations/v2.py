# DESC: `spec_eff_args` drops the captured references of an invoked closure value (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        EmbedInstr::Invoke { clo, args } => args@ + spec_caps(cl, clo),\n","        EmbedInstr::Invoke { clo, args } => args@,\n")
sub(d,f,"            let mut r = copy_args(args.as_slice());\n            push_caps(cl, *clo, &mut r);\n            r\n","            copy_args(args.as_slice())\n")
