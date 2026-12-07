# DESC: (F16) `capture` keeps a `once` `k`: the clause can resume a continuation that it gave to a value.
# EXPECT: 199 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, """        Instr::Capture => SS {
            k: if sig.kmode == Some(Mode::Once) {
                false
            } else {
                ss.k
            },
            ..ss
        },""", """        Instr::Capture => ss,""")
