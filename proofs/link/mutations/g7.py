# DESC: `moves_violations` reports each move as `moved_immovable` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/flows_moves.rs"
sub(d,f,"        if f.immovable[w] {","        if w < usize::MAX {")
