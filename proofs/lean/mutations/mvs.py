# DESC: the pad frame of `UnwTP` does not say that the cell of its `UnwindKont` local holds the fresh continuation (`s.heap.size = s.heap.size` for the heap fact in `KontAt`): `UnwindKont` can leave the continuation fresh while the clause frame goes on (`unwTP_step`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/PadFresh.lean"
s = p.read_text()
old = '    blk.stmts[G1.stmt]? = some st ∧ st.kind = .UnwindKont kl ∧ G1.cells[kl]? = some (some a) ∧\n    s.heap[a]? = some (some (.kont k)) ∧ r.frames ≠ []'
assert s.count(old) == 1
s = s.replace(old, '    blk.stmts[G1.stmt]? = some st ∧ st.kind = .UnwindKont kl ∧ G1.cells[kl]? = some (some a) ∧\n    s.heap.size = s.heap.size ∧ r.frames ≠ []')
old = '    ⟨bd, pblk, st, kl, a, hb, hpb, hst0, hkd, hcl, by rw [← hS1]; exact hva, hne⟩, hpost.1, hkE⟩,'
assert s.count(old) == 1
s = s.replace(old, '    ⟨bd, pblk, st, kl, a, hb, hpb, hst0, hkd, hcl, rfl, hne⟩, hpost.1, hkE⟩,')
p.write_text(s)
