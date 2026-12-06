# DESC: Effects glue validation, tokens: find_use does not compare the state of the Consume with the first node (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        if hit && s < nd.ann.lin.len() && same_flag(nd.ann.lin[s], a0.lin[s]) {""","""        if hit && s < nd.ann.lin.len() {""")
