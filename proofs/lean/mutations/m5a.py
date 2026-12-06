# DESC: a function of the machine is a `partial def` again.
# EXPECT: error: a partial def in the semantics
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "def deepFuel : Nat := 100000\n"
assert old in s
p.write_text(s.replace(old, old + "\npartial def loopForever (n : Nat) : Nat := loopForever n\n"))
