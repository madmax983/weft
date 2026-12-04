# DESC: W0405 does not check a mutation of the node against a read of the task (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_conflict.rs"
sub(d,f,"    ||| exists|m: int| 0 <= m < muts.len() && #[trigger] spec_any_right(ov, muts[m], tr)\n","    ||| exists|m: int| 0 <= m < muts.len() && #[trigger] spec_any_right(ov, muts[m], tr) && false\n")
sub(d,f,"        let m = muts[i];\n        if let Some(k) = find_right(m, tr, ov) {\n            return Some(TaskHit { task_place: tr[k], node_place: m, task_writes: false, free: None, lends: false });\n        }\n","        let m = muts[i];\n")
