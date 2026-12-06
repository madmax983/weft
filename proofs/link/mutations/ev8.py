# DESC: Effects glue validation spec: a call that does not take the slot counts as a cancel of the slot (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""crate::eff_embed::VInstr::Call { block, moves, .. } => moves.contains(s) && spec_aborts_first(p, block),""","""crate::eff_embed::VInstr::Call { block, moves, .. } => spec_aborts_first(p, block),""")
sub(d,f,"""EffInstr::Call { block, moves, .. } => holds_nat(moves.as_slice(), s) && aborts_first(p, *block),""","""EffInstr::Call { block, .. } => aborts_first(p, *block),""")
