# DESC: Growing index: `runs_add` puts the position 0 after the new position (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'    carry.push(i);\n','    carry.push(i);\n    carry.push(0);\n')
