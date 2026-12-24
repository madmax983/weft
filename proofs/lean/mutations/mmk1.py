# DESC: `KStrict` lets a call before the `resume` write the continuation local (`dest = dest` for `∀ t, bd.kont ≠ some (dest.local, t)`): the wake of a `sleep` stores the unit in that cell, and the cell no longer holds the fresh continuation (`sleep_wakeF`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "        (∀ o ∈ args.toList, ∃ c, o = .Const c) ∧ ∀ t, bd.kont ≠ some (dest.local, t))"
assert s.count(old) == 1
s = s.replace(old, "        (∀ o ∈ args.toList, ∃ c, o = .Const c) ∧ dest = dest)")
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    | some (kl, _) => d.local != kl\n    | none => true\n  | _ => false\n"
assert s.count(old) == 1
s = s.replace(old, "    | some (_, _) => true\n    | none => true\n  | _ => false\n")
old = "    refine .inr ⟨cal, args, dest, caps, n, u, rfl, fun o ho => ?_, fun t e => ?_⟩"
assert s.count(old) == 1
s = s.replace(old, "    refine .inr ⟨cal, args, dest, caps, n, u, rfl, fun o ho => ?_, rfl⟩")
old = "      | _ => simp\n    · rw [e] at ht\n      simp at ht"
assert s.count(old) == 1
s = s.replace(old, "      | _ => simp")
p.write_text(s)
