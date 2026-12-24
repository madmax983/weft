# DESC: `NestW` lets a nested record have an id that is not smaller than the id of the record that holds it (`x < j` -> `x ≤ j`): after the resume the records above the new top record need not be settled (`stack_resume_nest`, `contFrames_resume_nest`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      ids = j :: ids' ∧ (∀ x ∈ ids', x < j) ∧ NestW env tys B ann n s r.frames N' ids' (Q1 ++ below) ∧"
assert s.count(old) == 1
s = s.replace(old, "      ids = j :: ids' ∧ (∀ x ∈ ids', x ≤ j) ∧ NestW env tys B ann n s r.frames N' ids' (Q1 ++ below) ∧")
p.write_text(s)
