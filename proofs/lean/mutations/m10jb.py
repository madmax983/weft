# DESC: a `join` of the fragment may read a handle operand that is not a task handle local (no `tskOf` in the `Join` arm of `callFrag` and in `callFrag_join`): `join_step` cannot show that the local holds a task handle (`TsksAt.held`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Safety/Block.lean",
     "    ph.isEmpty && i.has h && tskOf tys bd h && freeOf (targets tys bd) i h && !upvarL bd h &&\n",
     "    ph.isEmpty && i.has h && freeOf (targets tys bd) i h && !upvarL bd h &&\n"),
    ("Weft/Safety/Join.lean",
     "    ∃ x d k, task = .Move ⟨x, #[]⟩ ∧ dest = ⟨d, #[]⟩ ∧ i.has x = true ∧ tskOf tys bd x = true ∧\n",
     "    ∃ x d k, task = .Move ⟨x, #[]⟩ ∧ dest = ⟨d, #[]⟩ ∧ i.has x = true ∧\n"),
    ("Weft/Safety/Join.lean",
     "  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpx, hx⟩, htx⟩, hfx⟩, hux⟩, hpd⟩, hks0⟩, hks⟩, hne⟩, hev⟩ := h\n",
     "  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpx, hx⟩, hfx⟩, hux⟩, hpd⟩, hks0⟩, hks⟩, hne⟩, hev⟩ := h\n"),
    ("Weft/Safety/Join.lean",
     "  exact ⟨x, d, k, rfl, rfl, hx, htx, hfx, hux, hk, hks.symm, hne, hev⟩\n",
     "  exact ⟨x, d, k, rfl, rfl, hx, hfx, hux, hk, hks.symm, hne, hev⟩\n"),
    ("Weft/Safety/Join.lean",
     "  obtain ⟨x, d, k, rfl, rfl, hhx, htx, hfx, hux, hkdk, hks, hdx, hev⟩ := callFrag_join hcf\n",
     "  obtain ⟨x, d, k, rfl, rfl, hhx, hfx, hux, hkdk, hks, hdx, hev⟩ := callFrag_join hcf\n  have htx : tskOf tys bd x = true := by assumption\n"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
