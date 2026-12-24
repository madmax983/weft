# DESC: `MultiOk` does not ask that a handler with a clause of the `multi` operation has a handled body of the flat set (`hd.handled = hd.handled` for `hd.handled ∈ S`): the frames above its mark can be frames that are not flat, so the record of the `perform` gets no `FlatTempl` (`chain_flat` in `stack_perform`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      (∃ p ∈ hd.clauses.toList, p.1 = op ∧ MultiClause env e op p.2) → hd.handled ∈ S ∧\n"
assert s.count(old) == 1
s = s.replace(old, "      (∃ p ∈ hd.clauses.toList, p.1 = op ∧ MultiClause env e op p.2) → hd.handled = hd.handled ∧\n")
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "        (S.contains hd.handled && hd.clauses.toList.all fun p => noUpB env p.2)) &&\n"
assert s.count(old) == 1
s = s.replace(old, "        (true && hd.clauses.toList.all fun p => noUpB env p.2)) &&\n")
old = "    · exact ⟨List.contains_iff_mem.mp h1, fun p hp cbb hcb => noUpB_sound (h2 p hp) hcb⟩\n"
assert s.count(old) == 1
s = s.replace(old, "    · exact ⟨rfl, fun p hp cbb hcb => noUpB_sound (h2 p hp) hcb⟩\n")
p.write_text(s)
