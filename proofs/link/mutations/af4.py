# DESC: Effects glue validation, tokens: the copy point of a `once` token need not have the slot live exactly when spec_tok_mid holds (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            && s < blk.nodes[first + j].ann.lin.len() && (blk.nodes[first + j].ann.lin[s as int] is Some) == mid
""","""            && s < blk.nodes[first + j].ann.lin.len()
""")
