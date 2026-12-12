# DESC: Input facts: the key of a place has no class of the last step (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'    (n, p.root.0, c.0, c.1)','    (n, p.root.0, 0u8, 0u32)')
