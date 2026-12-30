# DESC: a new task gets no result shape in its record (`shape := none` in `spawnTask` and `spawnRec`): the record does not tell which shape its result has, so the end of the task cannot give the shape that each handle of the task reads (stage SR, `spawn_child`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Sem/Machine.lean",
     "    shape := (env.prog.bodies[fr.body]?).bind (Weft.Safety.retShape env.tys) } }\n",
     "    shape := none } }\n"),
    ("Weft/Safety/Spawn.lean",
     "    sim := so, shape := (env.prog.bodies[fr.body]?).bind (retShape env.tys), handle := hd }\n",
     "    sim := so, shape := none, handle := hd }\n"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
