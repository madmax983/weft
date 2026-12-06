# DESC: Fact copies: `fact_graph` gives node 0 no successor (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'                succs: copy_of(&succ[i]),','                succs: if i == 0 {\n                    Vec::new()\n                } else {\n                    copy_of(&succ[i])\n                },')
