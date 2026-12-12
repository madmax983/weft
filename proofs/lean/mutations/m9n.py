# DESC: the result of a `perform` may go to a field of a local.
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = '    pd.isEmpty &&\n    match capEff tys bd i cap, kindOf tys bd l'
assert s.count(old) == 1
p.write_text(s.replace(old, '    match capEff tys bd i cap, kindOf tys bd l'))
