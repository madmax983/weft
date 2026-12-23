# DESC: Owner homes link: `thm_homes_owned` does not ask that the homes come from the pairs (`spec_homes_of`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/homes_link.rs"
sub(d,f,"""    requires
        spec_homes_owned(rows, vars, pairs),
        spec_homes_of(b, pairs, homes),
    ensures""","""    requires
        spec_homes_owned(rows, vars, pairs),
    ensures""")
