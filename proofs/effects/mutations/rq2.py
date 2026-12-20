# DESC: a quiet body can do anything after a perform (no `quiet_at` after a `perform`).
# EXPECT: 226 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
sub(d, "src/checker.rs", "(#[trigger] code[pc] is Perform && quiet_at(code, pc + 1))", "#[trigger] code[pc] is Perform")
