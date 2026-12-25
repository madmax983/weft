# DESC: The check `advanceB` does not ask for the name `advance` (`d.name == "advance"` -> `true`): another native function would be taken as a move of the clock (`advanceB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "(env.externs.find? (·.f == fn)).isNone && d.name == \"advance\" &&\n"
assert s.count(old) == 1
s = s.replace(old, "(env.externs.find? (·.f == fn)).isNone && true &&\n")
p.write_text(s)
