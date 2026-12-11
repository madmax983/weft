# DESC: Sorted index: `lower_bound` takes the wrong half of the positions (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sorted.rs"
sub(d,f,'        if K::le(k, &keys[p[mid]]) {','        if !K::le(k, &keys[p[mid]]) {')
