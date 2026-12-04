# DESC: `row_covered` reports a row with no effect as covered when no place holds it (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/summary_check.rs"
sub(d,f,"        None => false,","        None => true,")
