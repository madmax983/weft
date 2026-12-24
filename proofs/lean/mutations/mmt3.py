# DESC: `FreshMulti` lets the frames between the top frame and the mark of a fresh multi record be any frames (`w = w` for `∃ cf, w = .code cf`): a `handle` mark there would get a copy with the same handler id, and the first resume of the record fails (`stack_resume_multi`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Stack.lean"
s = p.read_text()
old = "      fs = .code f0 :: (Q ++ [.handle i c o]) → ∀ w ∈ Q, ∃ cf, w = .code cf\n"
assert s.count(old) == 1
s = s.replace(old, "      fs = .code f0 :: (Q ++ [.handle i c o]) → ∀ w ∈ Q, w = w\n")
p.write_text(s)
