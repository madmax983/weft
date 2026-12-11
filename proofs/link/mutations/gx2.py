# DESC: effect names: `name_hash` does not read the bytes of the name (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        h = (h * 31 + b[i] as usize) % m;','        h = (h * 31) % m;')
