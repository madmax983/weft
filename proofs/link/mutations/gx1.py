# DESC: Effect names: `names_of` gives the number of the last distinct name to each name (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        ids.set(t, id);\n','        ids.set(t, 0);\n')
