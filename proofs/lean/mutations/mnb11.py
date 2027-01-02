# DESC: Vec.clear can clear a Vec of heavy elements (ClearOk without e.flat, stage NB): the drops of heavy elements free buffers, so clear_step fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Push.lean"
s = p.read_text()
old = '  ∃ r e, args = #[.Move ⟨r, #[]⟩] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧\n    e.flat ∧ freeOf'
assert s.count(old) == 1
p.write_text(s.replace(old, '  ∃ r e, args = #[.Move ⟨r, #[]⟩] ∧ i.has r = true ∧ vrefOf tys bd r = some (.vec e) ∧\n    True ∧ freeOf'))
