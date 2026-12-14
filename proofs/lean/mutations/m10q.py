# DESC: a wake keeps the wait number of the task (`wake` with no `waitSeq + 1`, in the machine and in the proof records): a timer of an old `sleep` could wake the task again, also while it waits for a scope.
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ("Weft/Sem/Machine.lean",
     "    st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := v.orElse fun _ => x.wake }\n",
     "    st := .ready, wait := none, waitSeq := x.waitSeq, wake := v.orElse fun _ => x.wake }\n"),
    ("Weft/Safety/RunN.lean",
     "  { x with st := .ready, wait := none, waitSeq := x.waitSeq + 1, wake := some v }\n",
     "  { x with st := .ready, wait := none, waitSeq := x.waitSeq, wake := some v }\n"),
    ("Weft/Safety/Run.lean",
     "           tasks := #[{ tb with st := .ready, wait := none, waitSeq := tb.waitSeq + 1,\n",
     "           tasks := #[{ tb with st := .ready, wait := none, waitSeq := tb.waitSeq,\n"),
    ("Weft/Safety/Task.lean",
     "  { x with st := .ready, wait := none, waitSeq := x.waitSeq + 1 }\n",
     "  { x with st := .ready, wait := none, waitSeq := x.waitSeq }\n"),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1
    p.write_text(s.replace(old, new))
