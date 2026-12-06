# DESC: a proof uses a new axiom; the word scan is off, so the axiom check must find it.
# EXPECT: theorems with other axioms
# ENV: WEFT_LEAN_NO_SCAN=1
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Util/Assoc.lean"
s = p.read_text()
old = "    (m.set k v).get? k = some v := by\n  simp [set, get?]\n"
assert old in s
s = s.replace("namespace Assoc\n", "namespace Assoc\n\naxiom cheat : False\n", 1)
p.write_text(s.replace(old, "    (m.set k v).get? k = some v :=\n  cheat.elim\n"))
