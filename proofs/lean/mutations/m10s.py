# DESC: a `spawn` of the fragment may read a scope operand that is not a scope capability local (no `scpOf` in `callFrag` and in `callFrag_spawn`): the step could read a value that is not a scope.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Safety/Block.lean",
     "    py.isEmpty && i.has y && scpOf tys bd y && px.isEmpty && fnOf tys bd x && i.has x &&\n",
     "    py.isEmpty && i.has y && px.isEmpty && fnOf tys bd x && i.has x &&\n"),
    ("Weft/Safety/Spawn.lean",
     "      scpOf tys bd y = true ∧ fnOf tys bd x = true ∧ i.has x = true ∧ x ≠ y := by\n",
     "      True ∧ fnOf tys bd x = true ∧ i.has x = true ∧ x ≠ y := by\n"),
    ("Weft/Safety/Spawn.lean",
     "  obtain ⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩ := h\n  subst hpy; subst hpx\n  exact ⟨y, x, rfl, rfl, rfl, hy, hsy, hfx, hx, hne⟩\n",
     "  obtain ⟨⟨⟨⟨⟨hpy, hy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩ := h\n  subst hpy; subst hpx\n  exact ⟨y, x, rfl, rfl, rfl, hy, trivial, hfx, hx, hne⟩\n"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
