# DESC: Effects glue validation spec: a node of a chain need not go on to the next node (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,""" && blk.nodes[first + j].succ[0] == first + j + 1
""","""
""")
