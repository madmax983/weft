# DESC: `e_code`: a block that starts with `resume` keeps the `goto` at pc 0.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/eff_link.rs"
sub(d,f,"                if v_resume_first(b) {\n                    Instr::Resume\n                } else {\n                    Instr::Goto { targets: seq![1nat] }\n                }","                Instr::Goto { targets: seq![1nat] }")
