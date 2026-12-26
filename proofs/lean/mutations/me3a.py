# DESC: The check `clearB` does not ask for the name `Vec.clear` (`d.name == "Vec.clear"` -> `true`): another native function would be taken as a clear (`clearB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "(env.externs.find? (·.f == fn)).isNone && d.name == \"Vec.clear\" &&\n"
assert s.count(old) == 1
s = s.replace(old, "(env.externs.find? (·.f == fn)).isNone && true &&\n")
p.write_text(s)
