# DESC: Load: the checker facts of the link (`uses` of `dataflow_link.rs`) do not read `held`.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/dataflow_link.rs"
sub(d,f,"""        Instr::Load { src, held, .. } => src == v || held == v,""","""        Instr::Load { src, .. } => src == v,""")
