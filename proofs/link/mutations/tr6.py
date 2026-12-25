# DESC: `instr_groups_ok_m` drops `ret_ok_m` for an `Invoke` with a result.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/link/src/multi_link.rs"
sub(d,f,"            &&& ret_ok_m(sarg_sets(g, args) + cg[clo], arg_vars(args), ret)\n","")
