# DESC: Store variables exec: `change_roots` records no root that the facts change (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"""        if let Some(q) = at {
            out[q].push(x);
        }""","""        if let Some(q) = at {
        }""")
