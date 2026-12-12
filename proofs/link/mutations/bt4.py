# DESC: Input facts: `s_place_facts` reads `wildcard` as a one-place step (spec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'    &&& f.wildcard == (s.len() > 0 && spec_wild_step(s.last()))','    &&& f.wildcard == (s.len() > 0 && spec_one_step(s.last()))')
