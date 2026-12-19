# DESC: a new frame starts at block 0, not at the entry block of its body.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "  return { body := b, block := bd.entry, stmt := 0, cells, views, copyEnvs, henv, owned, lent }\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  return { body := b, block := 0, stmt := 0, cells, views, copyEnvs, henv, owned, lent }\n"))
