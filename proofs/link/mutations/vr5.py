# DESC: vrules: W0312 does not compare the parameter of the mutation and of the argument.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'            let hit = if i != jj {','            let hit = if i == i || jj == jj {')
