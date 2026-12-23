# DESC: W0504: drop the no-continuation rule at `Resume` (a clause of `fail` can resume).
# EXPECT: 260 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "            &&& sig.kmode != Some(Mode::Fail)\n            &&& rups_in(", "            &&& rups_in(")
