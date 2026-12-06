# DESC: B2+: `instr_groups_ok_m` does not check that the groups of a `JoinClo` value are the groups of its parts (`multi_link.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/multi_link.rs"
sub(d,f,"""            &&& forall|j: int| 0 <= j < cs.len() ==> cg.contains_key(#[trigger] cs[j])
            &&& cg[cdst] == cat_clos(cg, cs)""","""            &&& forall|j: int| 0 <= j < cs.len() ==> cg.contains_key(#[trigger] cs[j])""")
