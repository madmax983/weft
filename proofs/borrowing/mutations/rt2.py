# DESC: B1rc: a call takes the object away from handle `h` at a shared argument with the root group of `h` (`lemma_cell_fp`).
# EXPECT: 459 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/rc.rs",
    "        0 <= a < args.len(),\n        args[a].1,\n        ms.vars.contains_key(args[a].0),\n",
    "        0 <= a < args.len(),\n        ms.vars.contains_key(args[a].0),\n")
