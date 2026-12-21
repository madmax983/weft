# DESC: the body of an `on abort` function may have any terminator (`LeafB`): its frame can wait at a call above the unwinding (`Waits.not_leaf`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Unwind.lean"
s = p.read_text()
old = "    ∀ (j : Nat) (blk : Block), bd.blocks[j]? = some blk → OnAbT env bd blk.term.kind\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    ∀ (j : Nat) (blk : Block), bd.blocks[j]? = some blk → True\n"))
