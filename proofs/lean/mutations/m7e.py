# DESC: a call of the value of a function local that has no value.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    n.isSome && px.isEmpty && decide (dest.proj = #[]) && fnOf tys bd x && i.has x &&\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    n.isSome && px.isEmpty && decide (dest.proj = #[]) && fnOf tys bd x &&\n"))
