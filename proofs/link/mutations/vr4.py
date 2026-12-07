# DESC: vrules: W0703 does not look at `has_signature()`.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'            if sig && flag && !any_within(s, m, declared) {','            if flag && !any_within(s, m, declared) {')
