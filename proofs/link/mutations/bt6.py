# DESC: Input facts: `s_comparable` does not compare the roots (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'    &&& t.places@[a].root == t.places@[b].root\n','')
