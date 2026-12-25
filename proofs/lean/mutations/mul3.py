# DESC: `LentIn` says nothing of the cells of an unwinding (its conclusion -> `True`, stage UL): a lent cell of a frame inside an unwinding need not be a cell of a frame below, so a cell of the stack may be owned by no frame (`ownedIn_of_lentIn`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      (∃ l', x.ownCell l' = some a) ∨ ∃ w ∈ xs, ∃ l', w.cellOf l' = some a)) ∧ LentIn xs\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      True)) ∧ LentIn xs\n"))
