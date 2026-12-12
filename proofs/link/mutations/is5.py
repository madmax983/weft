# DESC: IR stores: a store through the reference in a variable (`StoreRoot::Via`) hits no root (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"        StoreRoot::Via(v) => crate::ir_held::spec_root_at(b, v, x),","        StoreRoot::Via(v) => false,")
sub(d,f,"        StoreRoot::Via(v) => crate::ir_held::root_at(b, v, x),","        StoreRoot::Via(v) => false,")
