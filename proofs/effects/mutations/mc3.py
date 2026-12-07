# DESC: (F16) the machine step of `capture` takes the record from the clause frame: a return no longer drops it.
# EXPECT: 197 verified, 4 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, """        stack: upd_top(s, adv(tf(s))),
        ..s
    }
}""", """        stack: upd_top(s, CFrame { k: None, ..adv(tf(s)) }),
        ..s
    }
}""")
