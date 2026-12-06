# DESC: B2+: the validator says that `JoinClo` reads no variable (`ir_embed.rs`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""        EmbedInstr::JoinClo { srcs, .. } => exists|k: int| 0 <= k < srcs@.len() && #[trigger] srcs@[k] == v,
""","")
s=open(d+"/"+f).read()
i=s.index("        EmbedInstr::JoinClo { srcs, .. } => {\n            let mut r: Vec<usize> = Vec::new();\n            push_ids")
j=s.index("            r\n        },\n", i)+len("            r\n        },\n")
open(d+"/"+f,"w").write(s[:i]+s[j:])
