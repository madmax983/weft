# DESC: Load: the embedding swaps `src` and `held` of a mirror `Load` (`embed_link.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/embed_link.rs"
sub(d,f,"""Instr::Load { dst: dst as nat, src: src as nat, held: held as nat }""","""Instr::Load { dst: dst as nat, src: held as nat, held: src as nat }""")
