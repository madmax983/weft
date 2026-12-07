# DESC: `ir_rc`: a handle can be a group root (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_rc.rs"
sub(d,f,"        0 <= h < b.nl && #[trigger] rc.handle@[h] is Some ==> !rc.root@[h] && rc.handle@[h]->0 < b.nl\n","        0 <= h < b.nl && #[trigger] rc.handle@[h] is Some ==> rc.handle@[h]->0 < b.nl\n")
sub(d,f,"                0 <= h2 < h && #[trigger] rc.handle@[h2] is Some ==> !rc.root@[h2] && rc.handle@[h2]->0 < nl\n","                0 <= h2 < h && #[trigger] rc.handle@[h2] is Some ==> rc.handle@[h2]->0 < nl\n")
sub(d,f,"            if rc.root[h] || r >= nl || !rc.root[r] {\n","            if r >= nl || !rc.root[r] {\n")
