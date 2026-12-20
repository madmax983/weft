# DESC: kept slots: the handler of a new stop capability can have clauses that are not inert.
# EXPECT: 227 verified, 1 errors
import sys; sys.path.insert(0, sys.argv[0].rsplit("/", 1)[0]); from _lib import sub
d = sys.argv[1]
f = "src/checker.rs"
sub(d, f, """            &&& is_stop(prog.blocks[body].sig, ss.env.len() as int) ==> forall|o: int|
                0 <= o < clauses.len() ==> #[trigger] inert(prog, clauses[o])
""", "")
