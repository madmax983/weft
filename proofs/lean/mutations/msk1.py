# DESC: `spawnSrcB` does not check `capEnv` (-> `true`): a `spawn` could take a closure with a kept or `ByRef` capture, whose cells are cells of the parent task (`spawnSrcB_sound`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = "           | _ => false) && capEnv tys c && !vecEnv tys c && retAllB env tys bs cb &&\n          spawnDestB"
assert s.count(old) == 1
s = s.replace(old, "           | _ => false) && true && !vecEnv tys c && retAllB env tys bs cb &&\n          spawnDestB")
p.write_text(s)
