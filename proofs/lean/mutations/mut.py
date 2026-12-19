# DESC: a literal of a linear struct type with no `on abort` is in the fragment (`linRvKind`): its record gets the flag "no `on abort`", and the unwinder fails on it (`linRv_safe`, `OwnInv.lflag`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Linear.lean"
s = p.read_text()
old = "      if (tys.adts[a]?.bind (·.on_abort)).isSome then\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      if true then\n"))
