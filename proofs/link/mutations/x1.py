# DESC: L5 exec: `filter` keeps the performs whose row test is the wrong one (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_rows.rs"
sub(d,f,"""        if contains(row, performs[i]) == inside {""","""        if contains(row, performs[i]) != inside {""")
