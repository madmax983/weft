# DESC: `unbound_nodes` does not start `unb` at a node that ends a variable (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_embed.rs"
sub(d,f,"        } else {\n            holds(b.nodes[i].kill.as_slice(), v) && !binds_var(&b.nodes[i].instr, v)\n        };\n        seen.push(start);","        } else {\n            false\n        };\n        seen.push(start);")
