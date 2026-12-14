# DESC: a `spawn` of the fragment may store its task handle in the function local that it moves (no `l != x` in `callFrag`): the store would write the moved cell (`spawn_step`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Block.lean',
     'x != y && pl.isEmpty && tskOf tys bd l && l != x && l != y',
     'x != y && pl.isEmpty && tskOf tys bd l && l != y'),
    ('Weft/Safety/Spawn.lean',
     '(dest = none ∨ ∃ l, dest = some ⟨l, #[]⟩ ∧ tskOf tys bd l = true ∧ l ≠ x ∧ l ≠ y ∧\n',
     '(dest = none ∨ ∃ l, dest = some ⟨l, #[]⟩ ∧ tskOf tys bd l = true ∧ True ∧ l ≠ y ∧\n'),
    ('Weft/Safety/Spawn.lean',
     '  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩, hpl⟩, htl⟩, hlx⟩, hly⟩, hel⟩ := h\n',
     '  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩, hpl⟩, htl⟩, hly⟩, hel⟩ := h\n'),
    ('Weft/Safety/Spawn.lean',
     '.inr ⟨l, rfl, htl, hlx, hly, hel⟩⟩',
     '.inr ⟨l, rfl, htl, trivial, hly, hel⟩⟩'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
