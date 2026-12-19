# DESC: the result local of a body of the fragment may be a task handle local (no `tret` in `fragB`): the `Return` would move a handle out (`Frag.noTskAtRet`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Block.lean',
     '  tret : tskOf tys bd bd.ret = false\n',
     '  tret : True\n'),
    ('Weft/Safety/Block.lean',
     '  !isEnvL bd bd.ret && !tskOf tys bd bd.ret && tedgesB tys bd ca &&\n',
     '  !isEnvL bd bd.ret && tedgesB tys bd ca &&\n'),
    ('Weft/Safety/Block.lean',
     '  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hi⟩, hb⟩, hk⟩, he⟩, hds⟩, hrt⟩, htr⟩, hte⟩, hten⟩, hud⟩, hur⟩ := h\n',
     '  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hi⟩, hb⟩, hk⟩, he⟩, hds⟩, hrt⟩, hte⟩, hten⟩, hud⟩, hur⟩ := h\n'),
    ('Weft/Safety/Block.lean',
     'by simpa using hrt, by simpa using htr, fun l hl',
     'by simpa using hrt, trivial, fun l hl'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
