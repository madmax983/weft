# DESC: vrules: `pinned` forgets the rule `pinned(T) :- opaque(T)`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_modes.rs"
sub(d,f,'        let ghost old = base@;\n        base.set(t.ix(), true);','        let ghost old = base@;')
