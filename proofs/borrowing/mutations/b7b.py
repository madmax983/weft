# DESC: Rule 4: `ret_own` takes the first argument as the argument of the result, so the first argument does not kill the anchor (`ret_ok_m`).
# EXPECT: 428 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "    if r.arg < vs.len() {\n        Some(vs[r.arg as int])\n",
    "    if r.arg < vs.len() {\n        Some(vs[0])\n")
