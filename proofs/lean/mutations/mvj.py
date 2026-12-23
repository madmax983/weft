# DESC: a capability field of `CapAt` need not be a field of the environment local (`x = x` for `isEnvL bd x = true`, with `capEff_sound` patched to match): the effect from the types (`capE_of_capAt`) and the load from the view (`perform_cap_run`) need the environment local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = "∃ x j, cap = .Local ⟨x, #[.Field j]⟩ ∧ isEnvL bd x = true ∧ envCapB tys bd j = some e"
assert s.count(old) == 1
s = s.replace(old, "∃ x j, cap = .Local ⟨x, #[.Field j]⟩ ∧ x = x ∧ envCapB tys bd j = some e")
old = "exact .inr (.inr ⟨x, j, rfl, hx, h⟩)"
assert s.count(old) == 1
p.write_text(s.replace(old, "exact .inr (.inr ⟨x, j, rfl, rfl, h⟩)"))
