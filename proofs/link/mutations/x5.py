# DESC: L5 exec: `started_check` gives no W0803 with no runtime (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_rows.rs"
sub(d,f,"""    let embedded = if no_runtime {
        filter(std_row, performs, true)
    } else {""","""    let embedded = if false {
        filter(std_row, performs, true)
    } else {""")
