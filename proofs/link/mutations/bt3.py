# DESC: Input facts: `place_facts` gives `unstable` for a wildcard step (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'                unstable: last.unstable,','                unstable: is_wild_step(last),')
