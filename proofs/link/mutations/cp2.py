# DESC: Fact copies: `w_facts` copies `owner` as `points_into` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/copies.rs"
sub(d,f,'        points_into: copy_of(&r.points_into),\n        mutates_at: copy_of(&r.mutates_at),','        points_into: copy_of(&r.owner),\n        mutates_at: copy_of(&r.mutates_at),')
