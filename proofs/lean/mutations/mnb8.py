# DESC: a Vec literal can have elements of any depth (vecLitOk without the depth check, stage NB): the buffers of deep elements are not in the tree of the cell at treeDepth, so vec_lit_step fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/VecLit.lean"
s = p.read_text()
old = '!ops.isEmpty && e.litH && e.ownOk && decide (e.depth ≤ flatDepth) &&'
assert s.count(old) == 1
p.write_text(s.replace(old, '!ops.isEmpty && e.litH && e.ownOk && true &&'))
