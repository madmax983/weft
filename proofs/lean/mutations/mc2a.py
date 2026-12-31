# DESC: `OthersHoldB` drops the fact that the step keeps the cells that the parents of the running task hold at a `fork` mark (`Keeps s s' b` -> `True`): but a child reads its item through a reference into those cells, so the switch rules can no longer show that the reference stays valid (stage C2).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = "  ∀ b, ForkHeld s b → ForkHeld s' b ∧ (b < s.heap.size → Keeps s s' b ∧ BufKeep s s' b)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  ∀ b, ForkHeld s b → ForkHeld s' b ∧ (b < s.heap.size → True ∧ BufKeep s s' b)\n"))
