# DESC: L5b mirror: the handled body of `esc_mirror` returns no capability, also when a carrier escapes.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/escape_link.rs"
sub(d,f,"""        seq![0nat]
    }
}""","""        Seq::empty()
    }
}""")
