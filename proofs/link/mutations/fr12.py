# DESC: Cover: `index_keys` links no key to the key before it with the same hash.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/verdict.rs"
sub(d,f,'        next.push(head[h]);\n','        next.push(NONE);\n')
