# DESC: (c) `Call` moves a slot that is not live.
# EXPECT: 181 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, "                0 <= j < moves.len() ==> ss.lin.contains_key(#[trigger] moves[j]) && ss.lin[moves[j]]\n                    == prog.blocks[block]", "                0 <= j < moves.len() ==> ss.lin[#[trigger] moves[j]]\n                    == prog.blocks[block]")
