# DESC: Effects certificate: `moves_multi` gives the pairs of `use_before_set` for `use_after_move` (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_refine.rs"
sub(d,f,"""    MovesMulti { use_after_move: mv.use_after_move, live_across_multi: lam }""","""    MovesMulti { use_after_move: mv.use_before_set, live_across_multi: lam }""")
