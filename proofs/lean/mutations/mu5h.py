# DESC: `UnwV` drops `AllAbort` from the abort case (`UnwF env s ∧ AllAbort env tys B` -> `UnwF env s ∧ True`): then the unwinding of a cancelled task that slept in a fresh clause can meet a body that cannot abort, and `unwFA_step` has no step (U5g.3 part A4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/LateFresh.lean"
s = p.read_text()
old = '  UnwT env tys B s ∨ UnwTH env tys B ann s ∨ (UnwF env s ∧ AllAbort env tys B)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  UnwT env tys B s ∨ UnwTH env tys B ann s ∨ (UnwF env s ∧ True)\n'))
