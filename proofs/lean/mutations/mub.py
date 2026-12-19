# DESC: the unwinder drops a task handle local (`unwL` without `tskOf`): a task handle is not a value with no linear id (`cellVal_unw`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '  !tskOf tys bd l && (match ownOf tys bd l with\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  true && (match ownOf tys bd l with\n'))
