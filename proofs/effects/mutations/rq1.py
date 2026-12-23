# DESC: drop the quiet-body rule at `Handle` (a clause with `rups` under a handled body that performs two times).
# EXPECT: 260 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "            &&& rups_quiet(prog, clauses, body)\n", "")
