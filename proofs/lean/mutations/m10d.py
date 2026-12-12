# DESC: The timer of a `sleep` does not wake the task (`fireTimers` compares the wrong wait number): the task waits and no timer can wake it, a deadlock (UB), so `sched_asleep` fails.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = '        let ok := ((← get).tasks[task]?).any fun x => x.st == .blocked && x.waitSeq == seq\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        let ok := ((← get).tasks[task]?).any fun x => x.st == .blocked && x.waitSeq == seq + 1\n'))
