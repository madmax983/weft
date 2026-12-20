# DESC: W0602: the abort rule ends a value only with a move, not with `unwound_at` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"""                    hit.set(i, live[i] && f.may_abort[i] && !kill[i] && !spared[i]);""","""                    hit.set(i, live[i] && f.may_abort[i] && !ends[i] && !spared[i]);""")
sub(d,f,"""                        kill@.len() == n,
                        spared@.len() == n,""","""                        kill@.len() == n,
                        ends@.len() == n,
                        spared@.len() == n,""")
