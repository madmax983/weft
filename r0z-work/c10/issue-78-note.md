Comment for issue #78 (draft of stage R0z C10; not posted)

A form of item 1 that the issue text does not name: the form of two levels.

    fn y2(n: u64, f: fn(fn())) / async { f(|| f(|| print(n))) }
    fn take(v: Vec<u64>) { print(v.len()) }
    fn main() / async {
        let v = [1]
        y2(2, |g| { take(v); g() })
    }

`y2` runs `f`, and gives `f` a closure that runs `f` again (no recursion). The value
is `once` (it moves `v`), and it runs two times. Main (565a57e) has this program in
scope with no error, and the oracle faults (HOLE): the summary of `y2` has a direct
plain run of `f` joined with the worst way of the code of a caller
(`sig::join_via` sets `via_only` to false when one run is direct, and the O2 rule
drops `many` of the foreign run), so the W0502 of the second run is lost.

Programs (work dir of C10, `weft-work/c10/p/`): `u_b6_once_bad.wf` (the form above),
`u_c5_wrap_once_bad.wf` (a wrapper of a `once` closure), `u_c6_value_once_bad.wf`
(`let yy = y2; yy(2, ..)`). Each is HOLE on main.

Stage C10 (the self form, `analysis::reentry`) does not change this form. But before
C10 a program that also had the recursive self form `fn y(f) { f(|| y(f)) }` was
pending (NESTED_TASK_RUN of `y`), and the pending rule rejected it with the W0502
of rule E. With C10 such a program is in scope, so the old hole of `y2` shows:
`tests/gate/probes/fixes/r0zc10/s11_with_old_hole_bad.wf` goes from `held` to
`HOLE`. The hole is in `y2`, not in the self form: the recursive twin with a `once`
value (`r01_once_bad`, `r12_once_pure_row_bad`) keeps the note and the W0502.
This hole needs its own fix stage (the smallest program is the one above).
