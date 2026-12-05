# DESC: L4 embedding: a `fail` operation of the mirror is a `once` operation of the model (`mode_of`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/eff_link.rs"
sub(d,f,"""        OpMode::Fail => Mode::Fail,""","""        OpMode::Fail => Mode::Once,""")
