# DESC: Store variables exec: `via_ok` accepts a store through a variable at a node that is not in the mirror (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"""            if s.node >= ch.len() {
                proof {
                    assert(spec_is_via(stores@[i as int]));
                }
                return false;""","""            if s.node >= ch.len() {
                return true;""")
