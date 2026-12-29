# DESC: the cells of the running task (`IsCellS`) include the cells of the other tasks (`contFrames s` -> `parkFrames s`): the footprint of a step then has the buffers of the other tasks, so a step could change them (stage C1, `notTaskBuf_of_own`, `othersKept_of_footP`).
# EXPECT: error: build failed
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Weft/Safety/Bufs.lean"
s = p.read_text()
old = "    ∃ w ∈ contFrames s, ∃ l : LocalId, w.cellOf l = some a\n\ntheorem IsCellS.isCell"
assert s.count(old) == 1
s = s.replace(old, "    ∃ w ∈ parkFrames s, ∃ l : LocalId, w.cellOf l = some a\n\ntheorem IsCellS.isCell")
old2 = "  h.imp id fun ⟨w, hw, l, hl⟩ => ⟨w, List.mem_append_left _ hw, l, hl⟩\n"
assert s.count(old2) == 1
p.write_text(s.replace(old2, "  h.imp id fun ⟨w, hw, l, hl⟩ => ⟨w, hw, l, hl⟩\n"))
