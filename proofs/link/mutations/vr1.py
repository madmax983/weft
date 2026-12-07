# DESC: vrules: `within_ix` does not compare the roots of the two places.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'    pp.root == pd.root && within(&pp.steps, &pd.steps)','    within(&pp.steps, &pd.steps)')
