# DESC: IR stores: a store that can write each root (`StoreRoot::Any`) hits no root (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"        StoreRoot::Any => true,","        StoreRoot::Any => false,",count=2)
