# DESC: Owner homes exec: `named_pairs` keeps no pair (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""        if p.1.is_some() {
            r.push(p);""","""        if false && p.1.is_some() {
            r.push(p);""")
