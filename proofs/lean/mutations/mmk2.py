# DESC: `PreRes` does not ask for `KStrict` blocks in a program with a `multi` operation (`True` for the `KStrict` of each block of `P`): a fresh clause frame can then write its continuation local before the `resume` (`fresh_strict`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "    (HasMulti env → ∀ b blk, P b → bd.blocks[b]? = some blk → KStrict tys bd blk)\n"
assert s.count(old) == 1
s = s.replace(old, "    (HasMulti env → ∀ b blk, P b → bd.blocks[b]? = some blk → True)\n")
old = "    fun hm b blk hb hblk => by subst hb; exact hS hm blk hblk⟩"
assert s.count(old) == 1
s = s.replace(old, "    fun _ _ _ _ _ => trivial⟩")
p.write_text(s)
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "    exact kstrictB_sound h1"
assert s.count(old) == 1
s = s.replace(old, "    trivial")
p.write_text(s)
