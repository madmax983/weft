# DESC: Load: the validator says that `Load` does not read `held` (`ir_embed.rs`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""        EmbedInstr::Load { src, held, .. } => src == v || held == v,
""","""        EmbedInstr::Load { src, .. } => src == v,
""")
sub(d,f,"""        EmbedInstr::Load { src, held, .. } => {
            let r = vec![*src, *held];""","""        EmbedInstr::Load { src, held, .. } => {
            let r = vec![*src];""")
sub(d,f,"""                    if v == *held {
                        assert(r@[1] == v);
                    }
""","")
