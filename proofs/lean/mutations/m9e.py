# DESC: a `resume` can name a local that does not hold a continuation.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '    pk.isEmpty && kontOf tys bd kl && i.has kl && dest.proj.isEmpty &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '    pk.isEmpty && i.has kl && dest.proj.isEmpty &&\n'))
