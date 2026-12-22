# DESC: `schedRound` does not take the task that it picks out of its run queue: the task runs and is still in a queue, so a queue has a task that is not ready.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = "def dequeue (t : Nat) (q : List Nat) : List Nat := q.erase t\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "def dequeue (t : Nat) (q : List Nat) : List Nat := if t ∈ q then q else []\n"))
