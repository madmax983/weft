# DESC: `ProgFrag.assert` does not ask that the bodies can abort (`AllAbort env tys B` -> `True`): the unwinding of a false condition has no proof (`stack_assert`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    ∀ o n u, blk.term.kind = .Assert o n u → AllAbort env tys B\n"
assert s.count(old) == 1
s = s.replace(old, "    ∀ o n u, blk.term.kind = .Assert o n u → True\n")
p.write_text(s)
