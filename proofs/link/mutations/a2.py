# DESC: `spec_kill_of` and `accepts` kill each variable at each node (spec and exec).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"    Seq::new(b.nodes@.len(), |n: int| v < b.groups@.len() && b.nodes@[n].kill@.contains(v))\n","    Seq::new(b.nodes@.len(), |n: int| v < b.groups@.len())\n")
sub(d,f,"            kill.push(holds(b.nodes[k].kill.as_slice(), v));\n","            kill.push(true);\n")
