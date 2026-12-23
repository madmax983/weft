# DESC: Owner homes link: `thm_homes_owned` does not ask that the homes come from the pairs with a home (`spec_named_of`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/homes_link.rs"
sub(d,f,"""    requires
        spec_homes_owned(rows, vars, pairs),
        spec_named_of(pairs, named),
        spec_homes_of(b, named, homes),
    ensures""","""    requires
        spec_homes_owned(rows, vars, pairs),
        spec_homes_of(b, named, homes),
    ensures""")
