# DESC: a `spawn` of the program fragment may move a function local that a live reference holds (no `freeOf` in the check and in `ProgFrag.spawn`): the move at the `spawn` could leave a dangling borrow.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Safety/ProgCheck.lean",
     "    py.isEmpty && px.isEmpty && ((srcsOf tys bd x).all (spawnSrcB env tys bs bd dest)) &&\n      freeOf (targets tys bd) i x && !upvarL bd x\n",
     "    py.isEmpty && px.isEmpty && ((srcsOf tys bd x).all (spawnSrcB env tys bs bd dest)) &&\n      !upvarL bd x\n"),
    ("Weft/Safety/ProgCheck.lean",
     "    obtain ⟨⟨⟨-, hall⟩, hfree⟩, hux⟩ := this\n    exact ⟨fun src hs => spawnSrcB_sound (hall src hs), hfree, by simpa using hux⟩\n",
     "    obtain ⟨⟨-, hall⟩, hux⟩ := this\n    exact ⟨fun src hs => spawnSrcB_sound (hall src hs), trivial, by simpa using hux⟩\n"),
    ("Weft/Safety/Stack.lean",
     "    freeOf (targets tys bd) (i0.run (stmtsInit blk blk.stmts.size)) x = true ∧ upvarL bd x = false\n  /-- Each `Fork` of a body",
     "    True ∧ upvarL bd x = false\n  /-- Each `Fork` of a body"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
