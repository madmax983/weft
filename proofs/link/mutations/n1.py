# DESC: W0405 does not check a write of the task against a read of the node (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_conflict.rs"
sub(d,f,"    ||| exists|a: int| 0 <= a < reads.len() && #[trigger] spec_any_left(ov, tw, reads[a])\n","    ||| exists|a: int| 0 <= a < reads.len() && #[trigger] spec_any_left(ov, tw, reads[a]) && false\n")
sub(d,f,"    let mut i: usize = 0;\n    while i < reads.len()\n","    let mut i: usize = reads.len();\n    while i < reads.len()\n")
