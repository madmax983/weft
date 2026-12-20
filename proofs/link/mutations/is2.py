# DESC: IR stores exec: `stores_ok` does not check that a binding of a variable with the home of a load root has a store (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"            if read && !store_at(b, stores, n, x) && !after_call(b, n, x) {","            if false && read && !store_at(b, stores, n, x) && !after_call(b, n, x) {")
