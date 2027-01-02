# DESC: `ClearOk` does not ask that no reference reads the receiver (`freeOf` -> `True`): the move of the receiver can then leave a reference to a moved cell (`clear_step`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Push.lean"
s = p.read_text()
old = "    e.flat ∧ freeOf (targets tys bd) i r = true ∧ kindOf tys bd l = some .unit ∧\n"
assert s.count(old) == 1
s = s.replace(old, "    e.flat ∧ True ∧ kindOf tys bd l = some .unit ∧\n")
p.write_text(s)
