# DESC: a part of an owning literal can be a Vec of heavy elements (OwnOp without e.flat, stage NB): a loose value has only flat buffers (BufsFlat), so ownOp_safe fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/OwnAgg.lean"
s = p.read_text()
old = '(∃ e, vecOf tys bd x = some e ∧ e.flat ∧ k = .vec e)'
assert s.count(old) == 1
p.write_text(s.replace(old, '(∃ e, vecOf tys bd x = some e ∧ True ∧ k = .vec e)'))
