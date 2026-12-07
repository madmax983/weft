# DESC: (F16) the state after a `capture` of the mirror keeps a `once` `k` (`eff_embed.rs`, spec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""        VInstr::Capture => VAnn { k: if sig.kmode == Some(OpMode::Once) { false } else { a.k }, ..a },""","""        VInstr::Capture => a,""")
