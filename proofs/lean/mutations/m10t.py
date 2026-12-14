# DESC: a `spawn` of the program fragment may start a closure with captures (no `envSize = 0` in the check, in `spawnSrcB_sound` and in `ProgFrag.spawn`): the new task would start with an environment that the first cut does not set up.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Safety/ProgCheck.lean",
     "           | _ => false) && envSize tys c == 0 && !vecEnv tys c && retAllB env tys bs cb\n",
     "           | _ => false) && !vecEnv tys c && retAllB env tys bs cb\n"),
    ("Weft/Safety/ProgCheck.lean",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ envSize tys c = 0 ∧\n",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ True ∧\n"),
    ("Weft/Safety/ProgCheck.lean",
     "        obtain ⟨⟨⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hz⟩, hv⟩, hr⟩ := h\n        refine ⟨c, d.body, cb, rfl, ⟨d, hd, rfl⟩, hm, entryOkB_sound env _ cb hcb he, hp, ?_, hz,\n",
     "        obtain ⟨⟨⟨⟨⟨hm, he⟩, hp⟩, hk⟩, hv⟩, hr⟩ := h\n        refine ⟨c, d.body, cb, rfl, ⟨d, hd, rfl⟩, hm, entryOkB_sound env _ cb hcb he, hp, ?_, trivial,\n"),
    ("Weft/Safety/Stack.lean",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ envSize tys c = 0 ∧\n",
     "      EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ True ∧\n"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
