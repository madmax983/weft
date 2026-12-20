# DESC: W0602: the rule of before (`abort_unhandled` does not read `unwound_at`, spec and exec), with the effects glue validation of now (it needs no abort point for a value that a node ends with no move).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_linear.rs"
sub(d,f,"""    &&& !spec_ends_linear(f, v, p)
    &&& !crate::flows::spec_has(f.unwound_at@, v, p)
    &&& !spec_has_on_abort(f, v)""","""    &&& !spec_ends_linear(f, v, p)
    &&& !spec_has_on_abort(f, v)""")
sub(d,f,"""                    hit.set(i, live[i] && f.may_abort[i] && !kill[i] && !spared[i]);""","""                    hit.set(i, live[i] && f.may_abort[i] && !ends[i] && !spared[i]);""")
sub(d,f,"""                            0 <= k < i ==> #[trigger] hit@[k] == (live@[k] && f.may_abort@[k]
                                && !kill@[k] && !spared@[k]),""","""                            0 <= k < i ==> #[trigger] hit@[k] == (live@[k] && f.may_abort@[k]
                                && !ends@[k] && !spared@[k]),""")
sub(d,f,"""                        kill@.len() == n,
                        spared@.len() == n,""","""                        ends@.len() == n,
                        spared@.len() == n,""")
