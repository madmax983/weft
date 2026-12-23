# DESC: Owner homes exec: `homes_owned` does not check that each pair has a variable of the facts (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_held.rs"
sub(d,f,"""    if vars.len() != pairs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < pairs.len()
        invariant
            vars@.len() == pairs@.len(),""","""    let mut i: usize = 0;
    while i < pairs.len()
        invariant""")
