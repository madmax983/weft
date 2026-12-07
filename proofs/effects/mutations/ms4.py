# DESC: model: the handle copies the moved values into the body and keeps them in the site.
# EXPECT: 197 verified, 4 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/model.rs"
sub(d, f, """        env: f.env + handle_rets(prog, benv, body),
        slots: remove_all(f.slots, moves),
        ..adv(f)""", """        env: f.env + handle_rets(prog, benv, body),
        ..adv(f)""")
