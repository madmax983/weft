# DESC: Homes link: `thm_glue_w0301_homes` does not ask for the homes of `mirror_homes` (`spec_homes_of`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/held_link.rs"
sub(d,f,"""        spec_accepts(b),
        spec_homes_of(b, pairs, homes),
        spec_held_ok(b, homes),""","""        spec_accepts(b),
        spec_held_ok(b, homes),""")
