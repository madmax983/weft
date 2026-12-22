# DESC: a scope with a failure does not say that the program has a scope (`ScopeOk`): the interrupt of its owner runs `fail`, and nothing says that the handlers of `Fail` can take it (`AllAbort.tmOk` in `late_ok`, stage X4).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "  (sc.failure ≠ none → AllAbort env tys B ∧ ¬ NoScopes env B ∧ ¬ NoSpawnE env) ∧\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  (sc.failure ≠ none → AllAbort env tys B ∧ True ∧ ¬ NoSpawnE env) ∧\n"))
