# DESC: `RetAbort` does not ask for `Abortable` bodies: the frames of the dropped continuation and the frames below it are not frames of an unwinding (`stack_clause_ret`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = '  (∃ blk, bd.blocks[bd.entry]? = some blk ∧ blk.term.kind = .Return) ∧\n    ∀ b bd\', B b → env.prog.bodies[b]? = some bd\' → Abortable tys bd\'\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  (∃ blk, bd.blocks[bd.entry]? = some blk ∧ blk.term.kind = .Return) ∧ True\n'))
