# DESC: `RootT` does not need that no handler of the program takes the effect (the conjunct and its check go): a `perform` of `Log` in a clause body whose continuation is fresh can go to a handler, not to the root handler (`stack_fresh_root`).
# EXPECT: error: build failed
import sys, pathlib
root = pathlib.Path(sys.argv[1])
p = root / "Weft/Safety/Unwind.lean"
s = p.read_text()
old = """d.name ≠ "Fail" ∧
    ∀ (hid : HandlerId) (hd : HandlerDecl), env.prog.handlers[hid]? = some hd → hd.effect ≠ e"""
assert s.count(old) == 1
p.write_text(s.replace(old, """d.name ≠ "Fail" ∧ True"""))
p = root / "Weft/Safety/ProgCheck.lean"
s = p.read_text()
old = """isStd env e && d.name != "Fail" &&
          env.prog.handlers.toList.all (fun hd => hd.effect != e)"""
assert s.count(old) == 1
s = s.replace(old, """isStd env e && d.name != "Fail" && true""")
old = """exact ⟨cap, op, args, dest, n, u, e, d, rfl, he, hd, h.1.1, h.1.2, fun hid hdl hh =>
          h.2 hdl (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh))⟩"""
assert s.count(old) == 1
s = s.replace(old, "exact ⟨cap, op, args, dest, n, u, e, d, rfl, he, hd, h.1.1, h.1.2, trivial⟩")
old = """  refine ⟨hn, fun hdl hm => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
  exact hh i _ (Array.getElem?_eq_getElem hi)"""
assert s.count(old) == 1
p.write_text(s.replace(old, "  exact ⟨hn, trivial⟩"))
