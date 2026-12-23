# DESC: an `on abort` function may `perform` `Fail` to the root (`RootT` and `rootTB` without the name check): the root `Fail` starts a second unwinding above the frame of the function, which the unwinder invariant does not cover (`not_onAbT_fail`, `stack_perform`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Unwind.lean"
s = p.read_text()
old = "isStd env e = true ∧ d.name ≠ \"Fail\" ∧\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "isStd env e = true ∧ True ∧\n"))
q = root / "Weft/Safety/ProgCheck.lean"
t = q.read_text()
old2 = "      | some d => isStd env e && d.name != \"Fail\" &&\n"
assert t.count(old2) == 1
t = t.replace(old2, "      | some d => isStd env e && d.name == d.name &&\n")
old3 = "rfl, he, hd, h.1.1, h.1.2, fun hid hdl hh =>"
assert t.count(old3) == 1
t = t.replace(old3, "rfl, he, hd, h.1.1, trivial, fun hid hdl hh =>")
old4 = "  refine ⟨hn, fun hdl hm => ?_⟩"
assert t.count(old4) == 1
q.write_text(t.replace(old4, "  refine ⟨by simp, fun hdl hm => ?_⟩"))
