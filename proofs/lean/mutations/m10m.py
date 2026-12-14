# DESC: a clean scope may have child tasks: a `ScopeWait` could wait.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = 'def ScopeClean (sc : Weft.Sem.ScopeRec) : Prop := sc.failure = none ∧ sc.children = []\n'
assert s.count(old) == 1
p.write_text(s.replace(old, 'def ScopeClean (sc : Weft.Sem.ScopeRec) : Prop := sc.failure = none\n'))
