# DESC: the start of a quantum keeps the wake value when an interrupt starts an unwinding (the old machine): then a later wake with no value gives that old value to a frame that waits, and the scheduler cannot show that the running task has no wake value (U5b.2c, `stale_wake.wf`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Sem/Machine.lean"
s = p.read_text()
old = """    setTask t fun x => { x with suspended := false, wake := none }
    if !(← checkInterrupt) then
      if let some v := task.wake then
        deliver env v"""
new = """    setTask t fun x => { x with suspended := false }
    if !(← checkInterrupt) then
      if let some v := task.wake then
        setTask t fun x => { x with wake := none }
        deliver env v"""
assert s.count(old) == 1
p.write_text(s.replace(old, new))
