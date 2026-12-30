# DESC: `forkFrag` accepts a destination that is a local of the closure environment (`!isEnvL` -> a true test): but the tuple of the fork then goes to a cell that the frame does not own (stage FK).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Block.lean"
s = p.read_text()
old = '  dest.proj.isEmpty && !isEnvL bd dest.local &&\n    branches.toList.all (fun o => match forkLocal o with'
assert s.count(old) == 1
p.write_text(s.replace(old, '  dest.proj.isEmpty && (isEnvL bd dest.local || true) &&\n    branches.toList.all (fun o => match forkLocal o with'))
