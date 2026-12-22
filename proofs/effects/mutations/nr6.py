# DESC: near perform: a perform of a `multi` or `fail` operation is near too.
# EXPECT: 252 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, "    &&& op_mode(prog, s, c, op) == Mode::Once\n    &&& prog.blocks[cl].code.len() > 0", "    &&& prog.blocks[cl].code.len() > 0")
