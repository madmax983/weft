# DESC: Store variables link: `thm_glue_w0301_via` does not ask for `spec_via_ok`.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/stores_link.rs"
sub(d,f,"""        spec_stores_ok(b, homes, st),
        spec_via_ok(b, rows, r, st),""","""        spec_stores_ok(b, homes, st),""")
