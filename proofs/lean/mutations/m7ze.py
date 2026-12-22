# DESC: a receiver from a field of the environment at a part that does not have its target shape.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = '        | some k0, some js, some k => heavyPath k0 js == some k\n'
assert s.count(old) == 1
p.write_text(s.replace(old, '        | some k0, some js, some _ => heavyPath k0 js == heavyPath k0 js\n'))
