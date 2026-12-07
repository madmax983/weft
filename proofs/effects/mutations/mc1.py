# DESC: (F16) `capture` does not need `k`: a clause can capture a `once` continuation that resumed.
# EXPECT: 199 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, """        Instr::Capture => {
            &&& ss.k
            &&& sig.kmode is Some""", """        Instr::Capture => {
            &&& sig.kmode is Some""")
