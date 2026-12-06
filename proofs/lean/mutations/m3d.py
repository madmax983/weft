# DESC: the join skips the last candidate tuple of each atom.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Spec/Datalog.lean"
s = p.read_text()
old = "  σs.flatMap fun σ => (cands a.rel).filterMap fun t => matchArgs σ a.args t\n"
assert old in s
p.write_text(s.replace(old, "  σs.flatMap fun σ => (cands a.rel).dropLast.filterMap fun t => matchArgs σ a.args t\n"))
