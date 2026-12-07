# DESC: vrules: `inside_ix` of a plain stated place does not look at the unstable steps below it.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'        pa.root == pd.root && inside_stated(&pa.steps, &pd.steps, false, None)','        pa.root == pd.root && within(&pa.steps, &pd.steps)')
