# DESC: Sorted index: `merge` takes the key of `b` when it is greater (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'            K::le(&keys[a[i]], &keys[b[j]])\n','            K::le(&keys[b[j]], &keys[a[i]])\n')
