# DESC: Effects glue validation: `flow_wf` does not check the second item of a pair (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""        if r[i].0 >= a || r[i].1 >= b {""","""        if r[i].0 >= a {""")
