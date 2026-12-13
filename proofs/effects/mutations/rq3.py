# DESC: `Resume` does not check that each index of `rups` is in the environment.
# EXPECT: 208 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "            &&& rups_in(sig, ss.env)\n", "")
