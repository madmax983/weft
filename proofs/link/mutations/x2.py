# DESC: L5 spec: the row of the runtime is the standard effects also with no runtime (`spec_runtime_row`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_rows.rs"
sub(d,f,"""    if no_runtime {
        Seq::empty()
    } else {
        std_row
    }""","""    std_row""")
