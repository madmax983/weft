# DESC: near perform: a perform from a near body through a handler further out is near too.
# EXPECT: 254 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "    &&& j + 2 == s.stack.len()\n", "")
