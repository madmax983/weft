# DESC: `FlatOk` lets a body of the flat set have a continuation local (`bd.kont = bd.kont` for `bd.kont = none`): a copy of a template frame of such a body has no `.clause` frame above it, so `KontTop` fails for the copy (`copy_resume`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/CopyInv.lean"
s = p.read_text()
old = "    (∀ blk ∈ bd.blocks.toList, FlatTerm env S blk.term.kind) ∧ bd.kont = none ∧\n"
assert s.count(old) == 1
s = s.replace(old, "    (∀ blk ∈ bd.blocks.toList, FlatTerm env S blk.term.kind) ∧ bd.kont = bd.kont ∧\n")
p.write_text(s)
p = root / "Weft/Safety/MultiChain.lean"
s = p.read_text()
old = "      (bd.blocks.all fun blk => flatTermB env S blk.term.kind) && bd.kont.isNone &&\n"
assert s.count(old) == 1
s = s.replace(old, "      (bd.blocks.all fun blk => flatTermB env S blk.term.kind) && true &&\n")
old = "      Option.isNone_iff_eq_none.mp hkn, waitsAtB_sound hw⟩"
assert s.count(old) == 1
s = s.replace(old, "      rfl, waitsAtB_sound hw⟩")
p.write_text(s)
