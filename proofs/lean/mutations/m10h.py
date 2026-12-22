# DESC: `checkInterrupt` at a scope frame does not ask that no scope has a failure (`safe_checkInterruptL`): the scope may unwind.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
for old, new in [
    ("    (hcn : t.cancel = true → s.frames.any isUnwind = true)\n    (hc : AllCode (s.frames.takeWhile (fun w => !isUnwind w)))\n    (hso : ScopesOk s) :\n",
     "    (hcn : t.cancel = true → s.frames.any isUnwind = true)\n    (hc : AllCode (s.frames.takeWhile (fun w => !isUnwind w)))\n    (hso : True) :\n"),
    ("  safe_checkInterruptL s t ht (fun h => by rw [hcn] at h; cases h) (fun w hw => hc w ((List.takeWhile_sublist _).subset hw)) hso\n",
     "  safe_checkInterruptL s t ht (fun h => by rw [hcn] at h; cases h) (fun w hw => hc w ((List.takeWhile_sublist _).subset hw)) trivial\n"),
]:
    assert s.count(old) == 1, old
    s = s.replace(old, new)
p.write_text(s)
