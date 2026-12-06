# DESC: Effects glue validation, linear uses: `lin_use_ok` does not check that a live slot has a value that is not moved (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""                    if s >= a0.lin.len() || (live && moved) {""","""                    if s >= a0.lin.len() {""")
