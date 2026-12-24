# DESC: `FlatTempl` lets a code frame of a template have views (`cf.views = cf.views` for `cf.views = []`): a copy of the frame then shares the lent cells of the views with the template, and the copy facts fail (`copy_resume`, `stack_resume_multi`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    (∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = [] ∧ cf.owned = []) ∨\n    (∃ i c o, w = .handle i c o ∧ ∀ cl ∈ c, cl.binds = [])"
assert s.count(old) == 1
s = s.replace(old, "    (∃ cf, w = .code cf ∧ cf.body ∈ S ∧ cf.views = cf.views ∧ cf.owned = []) ∨\n    (∃ i c o, w = .handle i c o ∧ ∀ cl ∈ c, cl.binds = [])")
p.write_text(s)
