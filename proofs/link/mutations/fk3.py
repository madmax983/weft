# DESC: (F16) the embedding maps a `capture` of the mirror to a `resume` of the model (`eff_link.rs`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/eff_link.rs"
sub(d,f,"""        VInstr::Capture => Instr::Capture,""","""        VInstr::Capture => Instr::Resume,""")
