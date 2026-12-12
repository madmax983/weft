# DESC: IR stores exec: `stores_ok` does not check that the mirror explains a store into a load root (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"            if hits(b, &s, x) && !binds_home(b, homes, s.node, x) && !crate::ir_held::touches(b, s.node, x) {","            if false && hits(b, &s, x) && !binds_home(b, homes, s.node, x) && !crate::ir_held::touches(b, s.node, x) {")
