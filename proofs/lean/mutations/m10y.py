# DESC: a `spawn` of the fragment may store its task handle in an environment local (no `isEnvL` in `callFrag`): the handle local would have no cell in the cell state (`spawn_step`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Block.lean',
     'tskOf tys bd l && l != x && l != y && !isEnvL bd l\n',
     'tskOf tys bd l && l != x && l != y\n'),
    ('Weft/Safety/Spawn.lean',
     '        isEnvL bd l = false) := by\n',
     '        True) := by\n'),
    ('Weft/Safety/Spawn.lean',
     '  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩, hpl⟩, htl⟩, hlx⟩, hly⟩, hel⟩ := h\n',
     '  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩, hpl⟩, htl⟩, hlx⟩, hly⟩ := h\n'),
    ('Weft/Safety/Spawn.lean',
     '.inr ⟨l, rfl, htl, hlx, hly, hel⟩⟩',
     '.inr ⟨l, rfl, htl, hlx, hly, trivial⟩⟩'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
