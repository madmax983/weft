# DESC: Input facts: `step_pairs` keeps only the pairs with `step_within` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/input_facts.rs"
sub(d,f,'                    if al || wi {','                    if wi {')
