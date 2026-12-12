# DESC: the unwinding of a frame keeps the frames below it without the cells of the frame dropped: a cell of the frame may stay a cell of the unwinding (`FramesU` has no `disj`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/UnwindInv.lean"
s = p.read_text()
old = '  disj : List.Pairwise Disj W\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  disj : True\n'))
