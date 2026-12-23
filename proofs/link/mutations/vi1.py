# DESC: Store variables exec: `via_ok` does not check that a store through a variable hits each root that the facts change (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"                if !hits(b, &s, xs[j]) {","                if false && !hits(b, &s, xs[j]) {")
