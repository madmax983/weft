# DESC: `RetAbort` does not ask for `Abortable` bodies: the frames of the dropped continuation and the frames below it are not frames of an unwinding (`stack_clause_ret`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '  RetTS env tys bd ia ∧ AllAbort env tys B ∧\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  RetTS env tys bd ia ∧ InnerOk env tys B ∧\n'))
