# DESC: `FlatOk` lets a foreign local of a body of the flat set be in a body that is not a handled body (`IsHandled env b` -> `True`): a callee frame of a template can then have lent cells, which are not cells of the frames below the `handle` mark (`notHB_foreign`, `chain_lentG`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/CopyInv.lean"
s = p.read_text()
old = "(bd.foreign l = true → upvarL bd l = true ∧ IsHandled env b) ∧"
assert s.count(old) == 1
s = s.replace(old, "(bd.foreign l = true → upvarL bd l = true ∧ True) ∧")
p.write_text(s)
p = root / "Weft/Safety/MultiChain.lean"
s = p.read_text()
old = "        (bd.foreign l = true → upvarL bd l = true ∧ IsHandled env b) ∧"
assert s.count(old) == 1
s = s.replace(old, "        (bd.foreign l = true → upvarL bd l = true ∧ True) ∧")
old = "        · exact ⟨hu, isHandledB_sound hh⟩"
assert s.count(old) == 1
s = s.replace(old, "        · exact ⟨hu, trivial⟩")
p.write_text(s)
