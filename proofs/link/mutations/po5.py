# DESC: `fact_rows` gives the rows of `performs_at` as `performs_once_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,"""        performs_once_at: rows2(t.performs_once_at),""","""        performs_once_at: rows2(t.performs_at),""")
