# DESC: W0504 exec: `rejected_uses` rejects no use (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""    if resume_allowed(Some(mode)) {
        return Vec::new();
    }
    copy_vec(uses)""","""    Vec::new()""")
