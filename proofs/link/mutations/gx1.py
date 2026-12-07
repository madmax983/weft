# DESC: effect names: `name_id` gives a new number without a look-up (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_names.rs"
sub(d,f,'        if same_name(x.reps[cur], s) {','        if false && same_name(x.reps[cur], s) {')
