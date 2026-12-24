# DESC: `MultiOk` does not ask that each `resume` of a clause body of the `multi` operation gives a value of the kind of the result (`b = b` for `ResumeAll`): the record of the `perform` gets no `ResumeAll` for `FreshMulti` (`stack_perform`), and a later resume could give a value of another kind.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    ∀ b, MultiClause env e op b → ResumeAll env tys (ann b).2 b vk\n"
assert s.count(old) == 1
s = s.replace(old, "    ∀ b, MultiClause env e op b → b = b\n")
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    (List.range env.prog.bodies.size).all fun b => !multiClauseB env e op b || resumeAllB env tys b vk\n"
assert s.count(old) == 1
s = s.replace(old, "    (List.range env.prog.bodies.size).all fun b => !multiClauseB env e op b || true\n")
i = s.index("  · by_cases hlt : b < env.prog.bodies.size\n    · rcases hra b hlt with h1 | h1")
j = s.index("      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hcb; cases hcb\n") + len("      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hcb; cases hcb\n")
s = s[:i] + "  · rfl\n" + s[j:]
p.write_text(s)
