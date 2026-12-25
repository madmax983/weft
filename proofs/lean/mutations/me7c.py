# DESC: `EnvArgVals` does not say that a flat view cell is not a cell of the frame (`∀ y, y ∉ f.lent → f.cells[y]? ≠ some (some caps[j])` -> `True`): a read of an argument can then move the cell, and `EnvArgVals.keep` fails.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Entry.lean"
s = p.read_text()
old = "      (∀ y : LocalId, y ∉ f.lent → f.cells[y]? ≠ some (some caps[j])) ∧ ¬ O caps[j]\n"
assert s.count(old) == 1
s = s.replace(old, "      True ∧ ¬ O caps[j]\n")
p.write_text(s)
