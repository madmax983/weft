# DESC: Glue inputs: `ir_cover` covers each node below the length of a map (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/glue.rs"
sub(d,f,"""            if r.node_of[x].is_some() {
                cover.set(x, true);
            }""","""            cover.set(x, true);""",count=2)
