# DESC: `checkInterrupt` at a scope frame does not ask that no scope has a failure (`safe_checkInterruptF`): the scope may unwind.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '    (hcn : t.cancel = false) (hc : AllCode s.frames) (hso : ScopesOk s) :\n    Safe checkInterrupt s fun r s\' => (r = false ∧ s\' = s ∧ NoLate s) ∨ (r = true ∧ LateFire s s\') := by\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    (hcn : t.cancel = false) (hc : AllCode s.frames) (hso : True) :\n    Safe checkInterrupt s fun r s\' => (r = false ∧ s\' = s ∧ NoLate s) ∨ (r = true ∧ LateFire s s\') := by\n'))
