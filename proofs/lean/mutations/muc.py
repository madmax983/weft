# DESC: the check of `InnerOk` does not take the body of a `spawn` as a body with an interrupt from below (`rootsB` with no `Spawn`): a handler of `Fail` of a child could have a fresh continuation when the parent cancels the child.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('ProgCheck.lean',
     '  | .Spawn _ _ (.Move ⟨x, _⟩) _ _ => (srcs.getD x []).filterMap (srcBodyB env)\n',
     ''),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
