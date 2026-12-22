# DESC: a body that can abort may hold a `Scope` terminator (`Abortable` without `NoScopeTerm`): the unwinding of a `Fail` could meet a scope frame.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '  LightBody bd ∧ (∀ l, unwL tys bd l = true ∨ LinAbL env tys bd l ∨ tskOf tys bd l = true) ∧ NoScopeTerm bd ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  LightBody bd ∧ (∀ l, unwL tys bd l = true ∨ LinAbL env tys bd l ∨ tskOf tys bd l = true) ∧ True ∧\n'))
