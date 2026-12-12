# DESC: `UnwindValue` may name a local with no value (its cell can hold anything).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stmt.lean"
s = p.read_text()
old = '  | .UnwindValue p _ => p.proj.isEmpty && i.has p.local && (kindOf tys bd p.local).isSome\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .UnwindValue p _ => p.proj.isEmpty && (kindOf tys bd p.local).isSome\n'))
