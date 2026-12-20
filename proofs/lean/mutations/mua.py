# DESC: the unwinder drops a local of any owning shape (`unwL` without `linFree`): a cell of a linear struct holds a live linear id, and the unwinder finds it (`cellVal_unw`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '    | some k => k.linFree\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    | some _ => true\n'))
