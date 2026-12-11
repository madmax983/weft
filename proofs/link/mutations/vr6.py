# DESC: vrules: W0203 reads the facts after the key of the parameter too and takes the stated place of another parameter of the call (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/sig_rules.rs"
sub(d,f,'        while y < idx.p.len() && !inside && <(usize, u32) as SortKey>::le(&keys[idx.p[y]], &kk)\n','        while y < idx.p.len() && !inside\n')
sub(d,f,'            if q.ix() == p.ix() && ii == i && inside_ix(s, a.ix(), d.ix()) {','            if q.ix() == p.ix() && inside_ix(s, a.ix(), d.ix()) {')
