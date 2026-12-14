# DESC: the children of a scope need not have larger task numbers than its owner (`ScopeOk` without `owner < c`): the proof of no deadlock (`SchedN.live`) has no task to run.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '  sc.failure = none ∧ ∀ c ∈ sc.children, sc.owner < c\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  sc.failure = none ∧ ∀ c ∈ sc.children, True\n'))
