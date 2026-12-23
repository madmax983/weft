# DESC: a local copy: the multi rule at a `multi` perform only through a capability whose effect has no `once` operation.
# EXPECT: 260 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Multi ==> all_many(sig, ss)\n", "            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Multi && !has_mode(prog, ss.env[cap as int], Mode::Once) ==> all_many(sig, ss)\n")
