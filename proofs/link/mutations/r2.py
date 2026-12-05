# DESC: `spec_result_ok` does not compare the group of the destination with the group of the result.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"""    forall|q: int| 0 <= q < s.len() ==> spec_has(d, #[trigger] s[q].root, s[q].path@ + path)
}""","""    forall|q: int| #![trigger s[q]] 0 <= q < s.len() ==> exists|j: int| #![trigger d[j]] 0 <= j < d.len() && d[j].root == s[q].root
}""")
