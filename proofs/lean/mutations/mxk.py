# DESC: the check of `InnerOk` does not ask that the list of the bodies is closed (`innerClosedB` checks only the roots): a body that a scope body calls could have a handler of `Fail` (stage X5).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('ProgCheck.lean',
     '  I.all fun b => (bodyTermsB env tys (fun srcs => edgesB env srcs b) b).all I.contains\n',
     '  I.all fun b => (bodyTermsB env tys (fun srcs => edgesB env srcs b) b).all fun _ => true\n'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
