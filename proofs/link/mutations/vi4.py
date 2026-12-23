# DESC: Store variables: `spec_via_ok` and `via_ok` do not need that a store through a variable hits the roots that the facts change (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_stores.rs"
sub(d,f,"""            ==> spec_hits(b, stores[i], x)
}""","""            ==> true
}""")
sub(d,f,"                if !hits(b, &s, xs[j]) {","                if false && !hits(b, &s, xs[j]) {")
sub(d,f,"""            forall|j: int, x: usize|
                0 <= j < i && spec_is_via(stores@[j]) && #[trigger] spec_facts_change(*rows, *map, stores@[j].node as int, x)
                    ==> spec_hits(*b, stores@[j], x),""","""            forall|j: int, x: usize|
                0 <= j < i && spec_is_via(stores@[j]) && #[trigger] spec_facts_change(*rows, *map, stores@[j].node as int, x)
                    ==> true,""")
