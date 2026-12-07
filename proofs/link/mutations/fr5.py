# DESC: Row form: `place_row` tests the first step for a wildcard.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'        (is_wild_step(&p.steps[n - 1]), is_one_step(&p.steps[n - 1]))','        (is_wild_step(&p.steps[0]), is_one_step(&p.steps[n - 1]))')
