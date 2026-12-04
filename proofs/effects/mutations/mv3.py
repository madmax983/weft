# DESC: (c) `Call` moves a value whose `on abort` flag is not the one of the parameter.
# EXPECT: 154 verified, 1 error
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, """                0 <= j < moves.len() ==> ss.lin.contains_key(#[trigger] moves[j]) && ss.lin[moves[j]]
                    == prog.blocks[block].sig.lins[j]""", """                0 <= j < moves.len() ==> ss.lin.contains_key(#[trigger] moves[j])""")
