# DESC: a call of a function item does not make the caller wait for the result.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "    await dest next\n    pushCode env (← mkFrame env b args (← top).henv)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    pushCode env (← mkFrame env b args (← top).henv)\n"))
