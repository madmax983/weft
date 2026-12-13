# DESC: a reborrow of a field of a shared target through a reference field of the environment.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/EnvRead.lean"
s = p.read_text()
old = "        | some kr, some js, some k => pathKind kr js == some k && (js.isEmpty || kr.uniq)\n"
assert s.count(old) == 1
p.write_text(s.replace(old, "        | some kr, some js, some k => pathKind kr js == some k && (js.isEmpty || true)\n"))
