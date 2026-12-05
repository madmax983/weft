# DESC: model: a return drops only a fresh `once` continuation, not a `multi` one that never resumed.
# EXPECT: 175 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "    let f = tf(s);\n    if holds_fresh(s, f) {\n", "    let f = tf(s);\n    if f.k is Some && fresh_once(s, f.k->0) {\n")
