# DESC: Homes exec: `mirror_homes` keeps the first home of a mirror variable whose pairs do not agree (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""            if old != h {
                proof {""","""            if old != h && false {
                proof {""")
