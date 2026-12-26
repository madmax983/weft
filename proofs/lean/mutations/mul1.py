# DESC: `Abortable` lets an upvar local hold a linear value (`upvarL bd l = false` -> `True`, stage UL): a lent cell of a frame of an unwinding could hold a linear value of the site (`frameInv_U`: `CellsU` asks for no linear id in a lent cell).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    upvarL bd l = false ∧ (LinAbL env tys bd l ∨ tskOf tys bd l = true)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    True ∧ (LinAbL env tys bd l ∨ tskOf tys bd l = true)\n"))
