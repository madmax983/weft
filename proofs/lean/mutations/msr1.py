# DESC: `spawnDestB` does not compare the task shape of the destination of a `spawn` with the result shape of the spawned body (-> `true`): a `join` could read a result of another shape (stage SR, `spawnDestB_sound`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "  | some p => decide (tskShape tys bd p.local = kindOf tys cb cb.ret)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "  | some p => true\n"))
