# DESC: a new frame gets no cell for its result.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "  if bd.ret < cells.size then cells := cells.set! bd.ret (some (← alloc .moved))\n"
assert s.count(old) == 1
p.write_text(s.replace(old, ""))
