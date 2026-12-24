# DESC: `MultiOk` lets a clause body of a handler of the `multi` operation have upvar locals (`upOf cbb l = upOf cbb l` for `upOf cbb l = none`): the mark of the template has binds, so the record of the `perform` gets no `FlatTempl` (`siteBinds_noUp` in `stack_perform`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      ∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb → ∀ l, upOf cbb l = none) ∧\n    ∀ b, MultiClause env e op b →"
assert s.count(old) == 1
s = s.replace(old, "      ∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb → ∀ l, upOf cbb l = upOf cbb l) ∧\n    ∀ b, MultiClause env e op b →")
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        (S.contains hd.handled && hd.clauses.toList.all fun p => noUpB env p.2)) &&\n"
assert s.count(old) == 1
s = s.replace(old, "        (S.contains hd.handled && hd.clauses.toList.all fun p => true)) &&\n")
old = "    · exact ⟨List.contains_iff_mem.mp h1, fun p hp cbb hcb => noUpB_sound (h2 p hp) hcb⟩\n"
assert s.count(old) == 1
s = s.replace(old, "    · exact ⟨List.contains_iff_mem.mp h1, fun p hp cbb hcb l => rfl⟩\n")
p.write_text(s)
