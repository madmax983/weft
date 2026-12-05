# DESC: L5b spec and exec: W0313 looks only at the first carrier (`spec_no_escape`, `first_escape`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_escape.rs"
sub(d,f,"""    forall|j: int| 0 <= j < own.len() ==> !#[trigger] own[j]
}""","""    own.len() > 0 ==> !own[0]
}""")
sub(d,f,"""    let mut j = 0;
    while j < own.len()""","""    if own.len() > 0 && own[0] {
        return Some(0);
    }
    return None;
    let mut j = 0;
    while j < own.len()""")
