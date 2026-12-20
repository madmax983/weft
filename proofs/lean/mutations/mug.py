# DESC: the `Chain` case of a timeout mark asks only one of the two parts of `TmOk` (`∨` for `∧`): after a timeout, a body may not abort, or a handler of the program could take the `fail` with a clause that resumes (`late_ok`, U5b).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Stack.lean"
s = p.read_text()
old = 'def TmOk (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=\n  AllAbort env tys B ∧'
assert s.count(old) == 1
p.write_text(s.replace(old, 'def TmOk (env : Env) (tys : Tys) (B : BodyId → Prop) : Prop :=\n  AllAbort env tys B ∨'))
