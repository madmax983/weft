# DESC: vrules: W0203 takes the stated place of another parameter of the call.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'            if q.ix() == p.ix() && ii == i && inside_ix(s, a.ix(), d.ix()) {','            if q.ix() == p.ix() && inside_ix(s, a.ix(), d.ix()) {')
