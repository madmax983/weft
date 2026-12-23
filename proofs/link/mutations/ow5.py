# DESC: Owner homes link: `thm_glue_w0301_owned` does not ask for `spec_homes_owned`.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/homes_link.rs"
sub(d,f,"""        spec_accepts(b),
        spec_homes_owned(rows, vars, pairs),""","""        spec_accepts(b),""")
