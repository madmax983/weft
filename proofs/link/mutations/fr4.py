# DESC: Row form: `is_wild_step` does not test `unstable`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/tables.rs"
sub(d,f,'        StepKind::Field { id } => id >= ONE_FIRST && s.unstable,','        StepKind::Field { id } => id >= ONE_FIRST,')
