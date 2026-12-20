# DESC: A fired timeout timer does not add its id to the expired ids: a sleeper that it wakes with no value would start its quantum with no fire and no value, and run its `sleep` again (U5b.2c).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "        modify fun s => { s with expired := s.expired ++ [id] }\n        let live ← liveFrames task\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        let live ← liveFrames task\n"))
