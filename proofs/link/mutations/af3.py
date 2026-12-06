# DESC: Effects glue validation, tokens: the Consume of a use need not see the state of the first node (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""            && blk.nodes[first + j].ann.lin[s as int] == blk.nodes[first].ann.lin[s as int]
""","""
""")
