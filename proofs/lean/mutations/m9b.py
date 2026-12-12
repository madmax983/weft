# DESC: a handler can have a clause body with an upvar local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  | some hd => decide (dest.proj = #[]) && bs.contains hd.handled && clausesB env hd &&\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  | some hd => decide (dest.proj = #[]) && bs.contains hd.handled &&\n'))
