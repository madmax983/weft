# DESC: Vec.append can append Vecs of heavy elements (AppendOk without e.flat, stage NB): the buffers of the target have no flat tags, so append_step fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Append.lean"
s = p.read_text()
old = '    vrefOf tys bd r = some (.vec e) ∧ e.flat ∧ freeOf (targets tys bd) i r = true ∧'
assert s.count(old) == 1
p.write_text(s.replace(old, '    vrefOf tys bd r = some (.vec e) ∧ True ∧ freeOf (targets tys bd) i r = true ∧'))
