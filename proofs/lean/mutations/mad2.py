# DESC: A call of `sim.clock.advance` in the program fragment gives its result to a local of kind `Int` (`some .unit` -> `some .int`): the unit does not fit the destination (`advance_step`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    (AdvanceCall env fn args dest n ∧ kindOf tys bd dest.local = some .unit)\n"
assert s.count(old) == 1
s = s.replace(old, "    (AdvanceCall env fn args dest n ∧ kindOf tys bd dest.local = some .int)\n")
p.write_text(s)
