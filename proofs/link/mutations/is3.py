# DESC: IR stores spec: `spec_stores_ok` does not need a store at a binding of a variable with the home of a load root.
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"""    &&& forall|n: int, x: usize|
        0 <= n < b.nodes@.len() && spec_load_root(b, x) && #[trigger] spec_binds_home(b, homes, n, x) ==> spec_store_at(
            b,
            stores,
            n,
            x,
        ) || spec_after_call(b, n, x)
""","")
