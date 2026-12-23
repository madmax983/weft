# DESC: Renews: `minus` keeps each pair of the first list, also a pair of the second list (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"""        if !pair_in(b, x, y) {
            r.push((x, y));""","""        if !pair_in(b, x, y) || true {
            r.push((x, y));""")
