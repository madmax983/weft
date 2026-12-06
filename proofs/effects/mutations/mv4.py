# DESC: (c) after `Call`, the moved slots stay live in the caller.
# EXPECT: 186 verified, 2 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "            env: ss.env + call_ret_effs(prog, ss.env, block, caps),\n            lin: remove_all(ss.lin, moves),\n", "            env: ss.env + call_ret_effs(prog, ss.env, block, caps),\n")
