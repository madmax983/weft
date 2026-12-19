# DESC: an `on abort` function may `perform` `Fail` to the root (`RootT` and `rootTB` without the name check): the root `Fail` starts a second unwinding above the frame of the function, which the unwinder invariant does not cover (`not_onAbT_fail`, `stack_perform`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Unwind.lean"
s = p.read_text()
old = "    env.tys.effects[e]? = some d ∧ isStd env e = true ∧ d.name ≠ \"Fail\"\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    env.tys.effects[e]? = some d ∧ isStd env e = true\n"))
q = root / "Weft/Safety/ProgCheck.lean"
t = q.read_text()
old2 = "      | some d => isStd env e && d.name != \"Fail\"\n"
assert t.count(old2) == 1
q.write_text(t.replace(old2, "      | some d => isStd env e && d.name == d.name\n"))
