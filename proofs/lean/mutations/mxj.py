# DESC: a scope can have a failure in a program whose bodies can not abort (`ScopeOk` with `InnerOk` for `AllAbort`): the parent unwinds after the failure of a child, and a frame may hold a linear value that the unwinding drops (stage X4).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "Weft/Safety"
for name, old, new in [
    ('Stack.lean',
     '  (sc.failure ≠ none → AllAbort env tys B ∧',
     '  (sc.failure ≠ none → InnerOk env tys B ∧'),
]:
    p = root / name
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
