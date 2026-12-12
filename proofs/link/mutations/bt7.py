# DESC: Input facts: `place_facts` gives no `param_rooted` for a place with steps (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'                param_rooted: rooted[i],\n','                param_rooted: false,\n')
