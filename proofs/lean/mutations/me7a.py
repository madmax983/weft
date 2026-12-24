# DESC: `envArgB` does not check that the kind of a flat environment field is the kind of the parameter (`kindOf tys cb l == some k` -> `true`): the check is not sound for the environment case of `ArgsTyped` (`envArgB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      | some k => kindOf tys cb l == some k\n      | none => false\n    | _ => false\n  | _ => false\n"
assert s.count(old) == 1
s = s.replace(old, "      | some k => true\n      | none => false\n    | _ => false\n  | _ => false\n")
p.write_text(s)
