# DESC: `SplitsOk` checks only one order of the two branches (the second conjunct is `True`): an item of the high side could conflict with an earlier item (stage F3, `no_race_of_splits`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Fan.lean"
s = p.read_text()
old = "  ∀ k i j, i < k → k ≤ j → j < n → ¬ C (acc i) (acc j) ∧ ¬ C (acc j) (acc i)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∀ k i j, i < k → k ≤ j → j < n → ¬ C (acc i) (acc j) ∧ True\n"))
