# DESC: a closure can own a `Vec` with a heavy element tag (`treeBufsO` reads a `Vec` with any tag, stage NB): then the buffers of a closure cell can hold heavy elements, and a move of a `Vec` into a closure (`ownLoose_move`) or out of one (`ownLoose_kill`) has no flat elements.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Bufs.lean"
s = p.read_text()
old = "      if t.all VTy.noVec then\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "      if true then\n"))
