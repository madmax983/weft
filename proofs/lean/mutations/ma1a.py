# DESC: The check `callB` takes each `assert` (`allAbortB env tys bs` -> `true`): a false condition would abort a task whose bodies cannot abort (`progFragB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "  | .Assert _ _ _ => allAbortB env tys bs\n"
assert s.count(old) == 1
s = s.replace(old, "  | .Assert _ _ _ => true\n")
p.write_text(s)
