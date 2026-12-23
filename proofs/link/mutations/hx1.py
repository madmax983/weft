# DESC: Exact homes exec: `mirror_homes` skips the pairs with no home (the old `named_pairs` relaxation; exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""        let (v, h) = pairs[i];
        if v >= g {
            return None;
        }
""","""        let (v, h) = pairs[i];
        if v >= g {
            return None;
        }
        if h.is_none() {
            i += 1;
            continue;
        }
""")
