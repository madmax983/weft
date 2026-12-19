# DESC: a `spawn` of the fragment may read a scope operand that is not a scope capability local (no `scpOf` in `callFrag` and in `callFrag_spawn`): the step could read a value that is not a scope.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Block.lean',
     'none _ =>\n    py.isEmpty && i.has y && scpOf tys bd y && px.isEmpty',
     'none _ =>\n    py.isEmpty && i.has y && px.isEmpty'),
    ('Weft/Safety/Block.lean',
     '(some ⟨l, pl⟩) _ =>\n    py.isEmpty && i.has y && scpOf tys bd y && px.isEmpty',
     '(some ⟨l, pl⟩) _ =>\n    py.isEmpty && i.has y && px.isEmpty'),
    ('Weft/Safety/Spawn.lean',
     '      scpOf tys bd y = true ∧ fnOf tys bd x = true ∧ i.has x = true ∧ x ≠ y ∧\n',
     '      True ∧ fnOf tys bd x = true ∧ i.has x = true ∧ x ≠ y ∧\n'),
    ('Weft/Safety/Spawn.lean',
     '  · obtain ⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩ := h\n',
     '  · obtain ⟨⟨⟨⟨⟨hpy, hy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩ := h\n'),
    ('Weft/Safety/Spawn.lean',
     'hy, hsy, hfx, hx, hne, .inl rfl⟩',
     'hy, trivial, hfx, hx, hne, .inl rfl⟩'),
    ('Weft/Safety/Spawn.lean',
     '  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩,',
     '  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hpx⟩,'),
    ('Weft/Safety/Spawn.lean',
     'hy, hsy, hfx, hx, hne, .inr',
     'hy, trivial, hfx, hx, hne, .inr'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
