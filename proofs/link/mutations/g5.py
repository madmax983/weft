# DESC: `reach_targets` stops the backward search also at a target that is a kill node (spec and exec of `spec_kill_at`).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"        (killm[k] && !tgtm[k]) || rank[k] < low\n","        killm[k] || rank[k] < low\n",2)
