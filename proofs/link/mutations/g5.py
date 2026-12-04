# DESC: `reach_targets` stops the backward search also at a target that is a kill node (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"kb.set(i, (kill[i] && !tgt[i]) || rank[i] < low);","kb.set(i, kill[i] || rank[i] < low);")
