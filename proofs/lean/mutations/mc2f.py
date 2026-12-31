# DESC: `ELocI` drops the fact that the cell of an item reference is held by a parent at its `fork` mark (`ForkHeld s b` -> `True`): then the parent can free the buffer under the reference, so the facts of an item reference argument fail (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '    (irefL tys bd r = true → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧ ForkHeld s b)\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (irefL tys bd r = true → (∀ x : LocalId, f.cells[x]? ≠ some (some b)) ∧ True)\n'))
