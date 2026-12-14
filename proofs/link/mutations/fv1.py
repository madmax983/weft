# DESC: IR refinement, late kills: fact_valid_at says valid when the node is in the least fixpoint of the facts.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_refine.rs"
sub(d,f,"""    q < out.len() && !out[q]
}""","""    q < out.len() && out[q]
}""")
