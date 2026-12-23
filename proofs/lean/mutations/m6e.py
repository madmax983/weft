# DESC: an enum shape counts as a unique shape for a write through a reference.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Inv.lean"
s = p.read_text()
old = '  | .enm _ _ | .vec _ | .lin _ _ | .cap _ | .kont | .scp | .tsk _ | .rng => false\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | .enm _ _ => true\n  | .vec _ | .lin _ _ | .cap _ | .kont | .scp | .tsk _ | .rng => false\n'))
