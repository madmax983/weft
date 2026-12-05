# DESC: `group_ok` does not compare the path of a `BorrowPath` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""            let r = has_group(gs[*dst].as_slice(), *x, path.as_slice(), e.as_slice(), false);""","""            let r = gs[*dst].len() > 0 && gs[*dst][0].root == *x;""")
