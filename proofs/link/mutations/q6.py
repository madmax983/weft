# DESC: L4 spec: the entry state of each block has `k` (`v_entry`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""        k: b.sig.kmode is Some,
    }""","""        k: true,
    }""")
