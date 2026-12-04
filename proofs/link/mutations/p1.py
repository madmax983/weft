# DESC: `group_ok` does not compare the path of a `BorrowPath` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""        EmbedInstr::BorrowPath { dst, x, path } => gs[*dst].root == *x && same_path(
            gs[*dst].path.as_slice(),
            path.as_slice(),
        ),""","""        EmbedInstr::BorrowPath { dst, x, path } => gs[*dst].root == *x,""")
