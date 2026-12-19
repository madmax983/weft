# DESC: a clause body that returns with a fresh continuation needs no `Abortable` bodies (`retAbortB` has no check of the bodies): a frame below the unwinding may own a linear value or a buffer.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '  retTB env cb && bs.all (abortB env tys) && plainL tys cb cb.ret\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '  retTB env cb && plainL tys cb cb.ret\n'))
