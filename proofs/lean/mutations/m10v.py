# DESC: a body of the fragment may have a task handle local other than the result among its entry locals (no `tentry` in `fragB`): a handle cell at the entry would not be in the cell state, and a `Return` could leave the handle (`at_entry`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Block.lean',
     '  tentry : ∀ l ∈ bd.entryLocals, l ≠ bd.ret → tskOf tys bd l = false\n',
     '  tentry : True\n'),
    ('Weft/Safety/Block.lean',
     'tedgesB tys bd ca &&\n  bd.entryLocals.all (fun l => l == bd.ret || !tskOf tys bd l) &&\n',
     'tedgesB tys bd ca &&\n'),
    ('Weft/Safety/Block.lean',
     '  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hi⟩, hb⟩, hk⟩, he⟩, hds⟩, hrt⟩, htr⟩, hte⟩, hten⟩, hud⟩, hur⟩, hid⟩ := h\n',
     '  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hi⟩, hb⟩, hk⟩, he⟩, hds⟩, hrt⟩, htr⟩, hte⟩, hud⟩, hur⟩, hid⟩ := h\n'),
    ('Weft/Safety/Block.lean',
     'retTskB_sound htr, fun l hl hne => by simpa [hne] using hten l hl,',
     'retTskB_sound htr, trivial,'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
