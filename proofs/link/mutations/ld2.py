# DESC: Load: the validator checks the groups of `dst` against the groups of `src`, not of `held` (`ir_embed.rs`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""        EmbedInstr::Load { dst, held, .. } => spec_all_in(gs[dst as int]@, gs[held as int]@, Seq::empty()),""",
"""        EmbedInstr::Load { dst, src, .. } => spec_all_in(gs[dst as int]@, gs[src as int]@, Seq::empty()),""")
sub(d,f,"""        EmbedInstr::Load { dst, held, .. } => all_in(gs[*dst].as_slice(), gs[*held].as_slice(), e.as_slice()),""",
"""        EmbedInstr::Load { dst, src, .. } => all_in(gs[*dst].as_slice(), gs[*src].as_slice(), e.as_slice()),""")
