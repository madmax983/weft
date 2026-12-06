# DESC: Glue inputs: `gen_rows` counts a mutation at a node with `writes_via` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""            let counts = (x.mutation.is_some() && !here) || x.other.is_some();""","""            let counts = x.mutation.is_some() || x.other.is_some();""")
