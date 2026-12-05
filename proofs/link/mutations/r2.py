# DESC: `spec_result_ok` does not compare the group of the destination with the group of the result.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""    spec_all_in(d, gs[args[arg as int].0 as int]@, path)
}""","""    let s = gs[args[arg as int].0 as int]@;
    forall|q: int| #![trigger s[q]] 0 <= q < s.len() ==> exists|j: int| #![trigger d[j]] 0 <= j < d.len() && d[j].root == s[q].root
}""")
