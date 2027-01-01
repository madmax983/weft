# DESC: `RetTS` allows a call of `sleep` in a program with a `multi` operation (`¬ HasMulti env` -> `True`): then `RetTS` does not give `RetT` in such a program, and a fresh clause frame that sleeps there is not `KStrict` (U5g.3 part B1).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '      (¬ HasMulti env ∧ SleepPre env tys bd ia (fun _ => True) b blk)) ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '      (True ∧ SleepPre env tys bd ia (fun _ => True) b blk)) ∧\n'))
