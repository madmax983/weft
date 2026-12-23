# DESC: `FlatTerm` lets a frame of a template wait at a call of a native intrinsic (`d.intrinsic = none` -> `d.intrinsic = d.intrinsic`), such as `with_timeout` or `sim.run`, which puts frames of a body that can be a handled body above it (`waits_notHB`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/CopyInv.lean"
s = p.read_text()
old = "        (d.body = none ∧ d.intrinsic = none ∧ d.name ≠ \"sleep\" ∧ d.name ≠ \"sim.clock.advance\"))"
assert s.count(old) == 1
s = s.replace(old, "        (d.body = none ∧ d.intrinsic = d.intrinsic ∧ d.name ≠ \"sleep\" ∧ d.name ≠ \"sim.clock.advance\"))")
p.write_text(s)
p = root / "Weft/Safety/MultiChain.lean"
s = p.read_text()
old = "          exact ⟨d, hd, .inr ⟨hb, h.1.1, h.1.2, h.2⟩⟩"
assert s.count(old) == 1
s = s.replace(old, "          exact ⟨d, hd, .inr ⟨hb, rfl, h.1.2, h.2⟩⟩")
p.write_text(s)
