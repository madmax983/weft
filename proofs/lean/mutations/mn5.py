# DESC: `nestTermB` does not check that the result of a `perform` in a nested clause goes to a local that is not the continuation local (`dest.local != kl` -> `true`): the check is not sound for `NestTerm` (`nestTermB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "      | some (kl, _) => dest.local != kl\n"
assert s.count(old) == 1
s = s.replace(old, "      | some (kl, _) => true\n")
p.write_text(s)
