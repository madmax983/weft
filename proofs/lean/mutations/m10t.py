# DESC: a `spawn` of the program fragment may start a closure with any captures (no `capEnv` in the check, in `spawnSrcB_sound` and in `ProgFrag.spawn`, stage SK): the new task could read cells of the frames of its parent.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Safety/ProgCheck.lean",
     "           | _ => false) && capEnv tys c && !vecEnv tys c && retAllB env tys bs cb &&\n          spawnDestB",
     "           | _ => false) && !vecEnv tys c && retAllB env tys bs cb &&\n          spawnDestB"),
    ("Weft/Safety/ProgCheck.lean",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧\n      vecEnv tys c = false ∧ RetAll env tys (· ∈ bs) cb ∧\n      ∀ l, dest",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ True ∧\n      vecEnv tys c = false ∧ RetAll env tys (· ∈ bs) cb ∧\n      ∀ l, dest"),
    ("Weft/Safety/ProgCheck.lean",
     "        obtain ⟨⟨⟨⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hz⟩, hv⟩, hr⟩, hdst⟩ := h\n        refine ⟨c, d.body, cb, rfl, ⟨d, hd, rfl⟩, hm, entryOkB_sound env _ cb hcb he, hp, ?_, hz,\n          hv, retAllB_sound hr, spawnDestB_sound hdst⟩\n",
     "        obtain ⟨⟨⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hv⟩, hr⟩, hdst⟩ := h\n        refine ⟨c, d.body, cb, rfl, ⟨d, hd, rfl⟩, hm, entryOkB_sound env _ cb hcb he, hp, ?_, trivial,\n          hv, retAllB_sound hr, spawnDestB_sound hdst⟩\n"),
    ("Weft/Safety/Stack.lean",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧\n      vecEnv tys c = false ∧ RetAll env tys B cb ∧\n      ∀ l, dest",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ True ∧\n      vecEnv tys c = false ∧ RetAll env tys B cb ∧\n      ∀ l, dest"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
