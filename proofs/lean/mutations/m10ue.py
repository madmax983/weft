# DESC: `scopeBodyB` accepts a scope body whose result local is an upvar local: the result local gets a new cell, and a lent cell for it would replace that cell (`scope_entry` needs `retUp`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "  decide (cb.ret < cb.locals.size) && decide (cb.ret ≠ scL) && !upvarL cb cb.ret &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  decide (cb.ret < cb.locals.size) && decide (cb.ret ≠ scL) && true &&\n"))
