# DESC: L5 mirror: each harness block handles effect 0, not the effect of the row (`r_handle_block`).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/rows_link.rs"
sub(d,f,"""VInstr::Handle { eff: row[i] as nat,""","""VInstr::Handle { eff: 0,""")
