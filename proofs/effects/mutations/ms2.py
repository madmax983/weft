# DESC: (c) after a handle, the checker keeps the moved slots live in the site.
# EXPECT: 179 verified, 3 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, """            env: ss.env + handle_ret_effs(prog, ss.env, eff, body),
            lin: remove_all(ss.lin, moves),
            ..ss""", """            env: ss.env + handle_ret_effs(prog, ss.env, eff, body),
            ..ss""")
