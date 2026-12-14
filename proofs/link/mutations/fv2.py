# DESC: IR refinement, late kills: spec_quiet allows each kill of a mirror variable, also for a variable that is invalid at q in the facts (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""            && !f.nodes@[q].uses@.contains(v as usize)) || spec_f_valid(f, v as usize, q))""","""            && !f.nodes@[q].uses@.contains(v as usize)) || true)""")
