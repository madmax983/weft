# DESC: a result local that is a task handle local may have no cell in the cell annotation at the entry (no `tretE` in `Frag`): the frame invariant at the entry of the body would not hold (`at_entryCI`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
for rel, old, new in [
    ('Weft/Safety/Block.lean',
     '  tretE : tskOf tys bd bd.ret = true → ∀ t, ca[bd.entry]? = some (some t) → t.has bd.ret = true\n',
     '  tretE : True\n'),
    ('Weft/Safety/Block.lean',
     'by simpa using hrt, retTskB_sound htr, fun l hl hne',
     'by simpa using hrt, (fun _ => trivial) htr, fun l hl hne'),
]:
    p = root / rel
    s = p.read_text()
    assert s.count(old) == 1, old
    p.write_text(s.replace(old, new))
