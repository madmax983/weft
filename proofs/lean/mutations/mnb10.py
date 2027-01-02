# DESC: Vec.push can push to a receiver of a Vec of heavy elements (PushOk without e.flat, stage NB): the buffers of the target cell then have no flat tags, and the store to the buffer (inv_bufStore) fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Push.lean"
s = p.read_text()
old = '  ∃ r o e, args = #[.Move ⟨r, #[]⟩, o] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧\n    e.flat ∧ freeOf'
assert s.count(old) == 1
p.write_text(s.replace(old, '  ∃ r o e, args = #[.Move ⟨r, #[]⟩, o] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧\n    True ∧ freeOf'))
