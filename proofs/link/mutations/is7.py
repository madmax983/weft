# DESC: IR stores link: `thm_glue_w0301_stores` does not ask for `spec_stores_ok`.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/stores_link.rs"
sub(d,f,"""        spec_held_ok(b, homes),
        spec_stores_ok(b, homes, st),
        inv(trace[0], ss0),""","""        spec_held_ok(b, homes),
        inv(trace[0], ss0),""")
