# Acceptance targets

A file here has bad cases that the checker accepts and that fault at run time. Its
`//~ CODE` markers give the correct result, not the result of today. The test `ir_targets` of
`weft-check` tells you when the checker reports each marker: then move the file to
`tests/programs`. The test `ir_targets` of `weft-interp` shows that each bad case faults.

There is no open target now. All targets of review round 3 are in `tests/programs`: 178 to 180
and 401 (F3-6) and 406 (F3-2). To add a target, put a `.wf` file here with functions
`fn bad_NAME()`, markers, and test blocks for the clean cases.
