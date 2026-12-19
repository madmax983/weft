# DESC: `WokeVal` does not say that an id of a mark of the stack is expired: a sleeper that a wake with no value made ready would start its quantum with no fire and no value, and run its `sleep` again (U5b.2c).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Sched.lean"
s = p.read_text()
old = "    (v = none ∧ ∃ x ∈ S.expired, TmIn x (S.frames.takeWhile (fun w => !isUnwind w)))\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    (v = none ∧ ∃ x, TmIn x (S.frames.takeWhile (fun w => !isUnwind w)))\n"))
