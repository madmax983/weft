# DESC: a read of a part of an owning local takes a shape that is not the shape of the part.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Rv.lean"
s = p.read_text()
old = "        match projKind (.ty k0) p.proj.toList with\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        match some VTy.int with\n"))
