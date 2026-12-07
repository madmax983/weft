# DESC: model: a perform of a `fail` operation captures a `multi` continuation.
# EXPECT: 198 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/model.rs", "multi: op_mode(prog, s, c, op) == Mode::Multi, used: false", "multi: op_mode(prog, s, c, op) != Mode::Once, used: false")
