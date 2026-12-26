# DESC: The fragment takes an `assert` whose condition has any kind (`== some .bool` -> `.isSome`): an `assert` of a value that is not a bool is UB (`assert_kind`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Block.lean"
s = p.read_text()
old = "  | .Assert o _ _ => opKindM tys bd i o == some .bool\n"
assert s.count(old) == 1
s = s.replace(old, "  | .Assert o _ _ => (opKindM tys bd i o).isSome\n")
p.write_text(s)
