# DESC: B2+ spec and exec: a captured reference is in the list of a wide closure value with a shared flag in place of a mutable one (`spec_cap_in`, `cap_in`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"exists|j: int| 0 <= j < a.len() && #[trigger] a[j].0 == x.0 && (x.1 ==> a[j].1)",
    "exists|j: int| 0 <= j < a.len() && #[trigger] a[j].0 == x.0")
sub(d,f,"forall|i: int| 0 <= i < j ==> !(#[trigger] a@[i].0 == x.0 && (x.1 ==> a@[i].1)),",
    "forall|i: int| 0 <= i < j ==> !(#[trigger] a@[i].0 == x.0),")
sub(d,f,"if a[j].0 == x.0 && (!x.1 || a[j].1) {", "if a[j].0 == x.0 {")
sub(d,f,"assert(0 <= j < a@.len() && a@[j as int].0 == x.0 && (x.1 ==> a@[j as int].1));",
    "assert(0 <= j < a@.len() && a@[j as int].0 == x.0);")
