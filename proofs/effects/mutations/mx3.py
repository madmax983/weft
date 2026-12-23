# DESC: model: a `multi` perform through a capability whose effect has a `once` operation captures a `once` continuation.
# EXPECT: 259 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs", "multi: op_mode(prog, s, c, op) == Mode::Multi, used: false", "multi: op_mode(prog, s, c, op) == Mode::Multi && !prog.effs[s.hinfo[c].eff].contains(Mode::Once), used: false")
