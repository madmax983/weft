# DESC: Rule 4: `is_own` takes each explicit argument as the reference itself, so no explicit argument kills a reference (`killed_mo`).
# EXPECT: 400 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/multi.rs",
    "    k < vs.len() && own == Some(vs[k])\n",
    "    k < vs.len() && own is Some\n")
