# DESC: `NestTerm` lets the `perform` of a nested clause put its result in the continuation local (`dest.local ≠ kl` -> `dest.local = dest.local`): the value of the `resume` would overwrite the continuation of the nested record (`stack_resume_nest`, `KontCell`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    ∀ kl t, bd.kont = some (kl, t) → dest.local ≠ kl"
assert s.count(old) == 1
s = s.replace(old, "    ∀ kl t, bd.kont = some (kl, t) → dest.local = dest.local")
p.write_text(s)
