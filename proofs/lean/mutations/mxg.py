# DESC: a handler of `Fail` can be above a scope or a timeout (`InnerOk` with `True` for `¬ Inner`): a second interrupt can come at the entry of the clause while its continuation is fresh and holds a scope mark (stage X5).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '    ¬ Inner env tys B b) ∧ FailH env tys B)',
     '    True) ∧ FailH env tys B)'),
    ('ProgCheck.lean',
     '    exact .inr ⟨fun hid hd e b hg he hde hcb hi =>\n      h3 hid hd e b hg he hde hcb (innerClosedB_sound h1 hi), h4⟩',
     '    exact .inr ⟨fun _ _ _ _ _ _ _ _ => trivial, h4⟩'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
