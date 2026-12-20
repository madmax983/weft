# DESC: Spared values: `live_ok` skips the abort point of a value with `on abort` instead of a spared value (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""                    if ma && !ends && !uw && !sp && !scan(p, b, first, len, s, Find::Abort) {""","""                    if ma && !ends && !uw && !oa && !scan(p, b, first, len, s, Find::Abort) {""")
