# DESC: `search` goes on past a kill node (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows.rs"
sub(d,f,"                if !kill_at(killm, tgtm, back, rank, low, fwd, p) {","                if kill_at(killm, tgtm, back, rank, low, fwd, p) || true {")
