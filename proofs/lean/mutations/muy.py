# DESC: the unwinder model finds a consumed linear value in a cell as if it were live (`foundAt`): the machine drops it, so the model and `extractLinear` disagree (`cell_extract_drop`, `liveIds_found`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/UnwindLin.lean"
s = p.read_text()
old = "    if S.lins[n]?.map (·.1) == some LinSt.live then [.strct x fs (some n)] else []\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "    [.strct x fs (some n)]\n"))
