# DESC: Sorted index: `bytes_le` puts a string after the strings that it starts (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'        if i >= b.len() {\n            return false;\n        }\n','        if i >= b.len() {\n            return true;\n        }\n')
