# DESC: The `in` form: `ret_ok` does not need the anchor group to survive the call (model).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="proofs/borrowing/src/model.rs"
sub(d,f,"            &&& !killed(gs, anchor_group(gs[r.arg as int].0, r.up))\n","")
