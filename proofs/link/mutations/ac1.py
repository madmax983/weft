# DESC: IR stores: a node right after any node counts as a node right after a call (`spec_after_call`, spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"            ==> spec_call_touches(b, p, x)\n}","            ==> true\n}")
sub(d,f,"        if into && !call_touches(b, p, x) {","        if false && into && !call_touches(b, p, x) {")
