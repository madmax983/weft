# DESC: `v_near_clauses`: a clause need not start with `resume` (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"#[trigger] clauses[o] < p.blocks.len() && v_resume_first(p.blocks[clauses[o] as int])","#[trigger] clauses[o] < p.blocks.len()")
