//! A differential test of the checker for `multi` operations that keep
//! references.
//!
//! A later `resume` runs a copy of the frames of the time of the operation.
//! The first run can change a list and then give a new value to the
//! reference into it. The copy starts with the old value. A read of a freed
//! cell that the oracle finds must be an error of the checker.
//!
//! `COPIED_REFS_FROM` and `COPIED_REFS_COUNT` select other seeds, and
//! `COPIED_REFS_GAP=1` prints each body of the proof gap
//! (`differential/seeded.rs`). The programs of a part of a local (a field or
//! a tuple field) that a call gives to a `multi` callee use `COPIED_PARTS`.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, assert_faults, Case, Outcome, Rng};
use std::fmt::Write as _;
use std::sync::OnceLock;

/// The effect and the fixed functions of each program.
const HEAD: &str = r"effect C { multi fn pick() -> bool
multi fn put(x: &u64)
fn one(x: &u64) }
struct H<T> { r: T, n: u64 }
struct S { v: Vec<u64> }
fn hold(b: Rc<S>) / C { let r = &b.v[0]
if pick() { print(1) }
print(r) }
fn ask(x: &u64) -> &u64 in x.. / C { if pick() { x } else { x } }
fn askg<T>(x: T) -> T / C { if pick() { x } else { x } }
fn both(f: fn()) / C { f()
if pick() { f() } }
";

/// The names in scope.
#[derive(Clone)]
struct Scope {
    /// The lists.
    lists: Vec<String>,
    /// The places that hold a reference and can get a new one: a local or a
    /// field.
    refs: Vec<String>,
    /// The closures.
    closures: Vec<String>,
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of functions before this one.
    calls: usize,
    /// The number of names made.
    made: usize,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// A place that holds a reference: `q` never gets a new value.
    fn held(&mut self, sc: &Scope) -> String {
        if sc.refs.is_empty() || self.rng.chance(20) {
            "q".to_string()
        } else {
            self.rng.pick(&sc.refs)
        }
    }

    /// A reference.
    fn value(&mut self, sc: &Scope) -> String {
        let r = if self.rng.chance(50) {
            format!("&{}[0]", self.rng.pick(&sc.lists))
        } else {
            self.held(sc)
        };
        match self.rng.below(9) {
            0 => format!("ask({r})"),
            1 => format!("askg({r})"),
            _ => r,
        }
    }

    /// A new local or a struct that holds a reference.
    fn holder(&mut self, sc: &mut Scope) -> String {
        let e = self.value(sc);
        if self.rng.chance(50) {
            let r = self.name("r");
            sc.refs.push(r.clone());
            format!("let {r} = {e}")
        } else {
            let h = self.name("h");
            sc.refs.push(format!("{h}.r"));
            format!("let {h} = H {{ r: {e}, n: 1 }}")
        }
    }

    /// A change of a list, then perhaps a new value of `x`.
    fn change(&mut self, sc: &Scope, x: &str) -> String {
        let push = format!("{}.push(3)", self.rng.pick(&sc.lists));
        if x != "q" && self.rng.chance(50) {
            format!("{push}\n{x} = {}", self.value(sc))
        } else {
            push
        }
    }

    /// `count` statements in a new scope.
    fn block(&mut self, depth: usize, sc: &Scope, count: usize) -> String {
        let mut sc = sc.clone();
        let lines: Vec<String> = (0..count).map(|_| self.stmt(depth, &mut sc)).collect();
        lines.join("\n")
    }

    /// A statement. A new name goes into `sc`.
    fn stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        if sc.refs.is_empty() {
            return self.holder(sc);
        }
        let x = self.held(sc);
        match self.rng.below(23) {
            0 | 1 => self.holder(sc),
            2 | 3 if x != "q" => format!("{x} = {}", self.value(sc)),
            4 => {
                let w = self.name("w");
                sc.lists.push(w.clone());
                format!("let {w} = [7]")
            }
            5 => format!("{}.push(4)", self.rng.pick(&sc.lists)),
            6 | 7 if depth < 3 => {
                let ch = self.change(sc, &x);
                format!("if pick() {{\n{ch}\n}} else {{ print({x}) }}")
            }
            8 if depth < 3 => {
                let b = self.block(depth + 1, sc, 2);
                format!("if pick() {{\n{b}\n}} else {{ print({x}) }}")
            }
            9 => {
                let b = self.name("b");
                let ch = self.change(sc, &x);
                format!("let {b} = pick()\n{ch}\nif {b} {{ print({x}) }}")
            }
            10 => {
                let (e, ch) = (self.value(sc), self.change(sc, &x));
                format!("put({e})\n{ch}\nprint({x})")
            }
            11 if depth < 1 && x != "q" => {
                let i = self.name("i");
                let (e, ch) = (self.value(sc), self.change(sc, &x));
                format!("for {i} in 0..2 {{\n{x} = {e}\nif pick() {{\n{ch}\n}}\nprint({x})\n}}")
            }
            12 => {
                let f = self.name("f");
                let w = self.rng.pick(&sc.lists);
                let body = match self.rng.below(5) {
                    0 => format!("{w}.push(2)"),
                    1 => format!("if pick() {{ print({x}) }}"),
                    2 => format!("put({x})"),
                    _ => format!("print({x})"),
                };
                sc.closures.push(f.clone());
                format!("let {f} = || {{ {body} }}")
            }
            13 if !sc.closures.is_empty() => format!("{}()", self.rng.pick(&sc.closures)),
            14 if !sc.closures.is_empty() => {
                let (f, ch) = (self.rng.pick(&sc.closures), self.change(sc, &x));
                match self.rng.below(2) {
                    0 => format!("both({f})"),
                    _ => format!("if pick() {{\n{ch}\n}} else {{ {f}() }}"),
                }
            }
            15 => format!("one({})", self.value(sc)),
            16 if self.calls > 0 => {
                let (i, w) = (self.rng.below(self.calls), self.rng.pick(&sc.lists));
                format!("t{i}(&{w}, {x}, b.clone())")
            }
            17 if depth < 2 => {
                let f = self.name("f");
                let count = 1 + self.rng.below(3);
                let body = self.block(depth + 2, sc, count);
                sc.closures.push(f.clone());
                format!("let {f} = || {{\n{body}\n}}")
            }
            18 if depth < 2 => {
                let (f, p, e) = (self.name("f"), self.name("p"), self.value(sc));
                let mut inner = sc.clone();
                inner.refs.push(p.clone());
                let count = 1 + self.rng.below(3);
                let body = self.block(depth + 2, &inner, count);
                format!("let {f} = |{p}: &u64| {{\n{body}\n}}\n{f}({e})")
            }
            19 => {
                let (f, p, e) = (self.name("f"), self.name("p"), self.value(sc));
                let op = self.rng.pick(&["put", "one"]);
                format!("let {f} = |{p}: &u64| {{ {op}({p}) }}\n{f}({e})")
            }
            20 => {
                let k = self.name("k");
                sc.lists.push(format!("{k}.v"));
                format!("let {k} = b.clone()")
            }
            21 if depth < 2 => {
                let (i, w) = (self.name("i"), self.rng.pick(&sc.lists));
                format!("for {i} in 0..2 {{\n{w}.push(5)\nhold(b.clone())\n}}")
            }
            22 => format!("hold(b.clone())\n{}.push(6)", self.rng.pick(&sc.lists)),
            _ => format!("print({x})"),
        }
    }
}

/// The code of the clauses. The first one of each list is the plain one.
const PICKS: &[&str] = &[
    "resume(true)\nresume(false)",
    "resume(false)\nprint(o)\nresume(true)",
    "resume(true)\no = &z[0]\nresume(false)",
    "resume(true)\nv.push(1)\nresume(false)",
    "resume(true)",
];
const PUTS: &[&str] = &[
    "resume(())",
    "resume(())\nresume(())",
    "o = x\nresume(())",
    "print(o)\no = x\nresume(())\nresume(())",
    "resume(())\nprint(x)\nresume(())",
    "resume(())\no = x\nresume(())",
    "l.push(x)\nresume(())",
];
const ONES: &[&str] = &[
    "resume(())",
    "print(x)\nresume(())",
    "o = x\nresume(())",
    "print(o)\nresume(())",
];

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let calm = 10 * rng.below(10);
    let count = rng.below(3);
    let mut src = HEAD.to_string();
    let scope = |lists: &[&str]| Scope {
        lists: lists.iter().map(ToString::to_string).collect(),
        refs: Vec::new(),
        closures: Vec::new(),
    };
    for i in 0..count {
        let lines = 2 + rng.below(3);
        let mut writer = Writer {
            rng: &mut rng,
            calls: i,
            made: 0,
        };
        let body = writer.block(0, &scope(&["w", "b.v"]), lines);
        writeln!(
            src,
            "fn t{i}(w: &Vec<u64>, q: &u64, b: Rc<S>) / mut(w), mut(S.v), C {{\n{body}\n}}"
        )
        .unwrap();
    }
    let lines = 2 + rng.below(4);
    let mut writer = Writer {
        rng: &mut rng,
        calls: count,
        made: 0,
    };
    let body = writer.block(0, &scope(&["v", "z", "b.v"]), lines);
    let [pick, put, one] = [PICKS, PUTS, ONES].map(|all| {
        if rng.chance(calm) {
            all[0]
        } else {
            rng.pick(all)
        }
    });
    let end = rng.pick(&["()", "print(o)", "print(v.len())"]);
    writeln!(
        src,
        "fn main() {{\nlet z = [5]\nlet v = [6]\nlet u = [8]\nlet b = Rc.new(S {{ v: [2] }})\nlet o = &z[0]\nlet q = &u[0]\nlet l = Vec.new()\nl.push(&u[0])\nhandle C {{ fn pick() {{ {pick} }}\nfn put(x) {{ {put} }}\nfn one(x) {{ {one} }} }} in {{\n{body}\n}}\n{end}\n}}"
    )
    .unwrap();
    (src, format!("{count} functions"))
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("COPIED_REFS", 8000, program))
}

#[test]
fn a_fault_in_a_copy_of_the_frames_is_an_error() {
    assert_faults("COPIED_REFS", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count. The first count is
/// 3234, most of them "a kill that is not a binding or the end of a
/// version" (2771). The mirror binds the copy of the frame that holds a
/// reference where the reference gets its value before the operation, and
/// a `Copy` node of a join of versions is a choice of borrows after the new
/// starts of the copied locals (`embed::frame_copy_binds`,
/// `embed::reentry_starts`): 2761. Most of the rest (2295) have the same
/// reason. In a sample, it is the variable "the copy of the frame that `f`
/// runs" of a re-entry through a handler of a caller
/// (`handlers::frame_vars`). The mirror binds that variable at each kill
/// that a later node reads, also at a node that runs no code, and for a
/// root that a node starts it is a choice of borrows at each depth
/// (`embed::foreign_ref_binds`): 1667, 1219 of them with the same reason.
/// In about 850 of these it is the same variable. In 476 of them, the new
/// `CallRet` node of a re-entry of a call with a result
/// (`embed::reentered_rets`) reads the arguments of the call again, where
/// they are invalid or not bound. The callee does not read them again on
/// the re-entry: the new node reads a new variable that the re-entry
/// gives the value of the copy of the frame (`embed::reentry_value`,
/// program 384): 1324, 886 of them with the same reason. A closure that
/// gives a captured reference to an operation gives the clause only the
/// place of the reference (`Given::exact`, corpus program 376): the checker
/// accepts one more function, and one body of it has no borrowing proof:
/// 1325, 887 of them with the same reason. A shadow variable of a reference
/// through an `Rc` handle ("`rc` object behind `h`") that a `Copy` node
/// ends has no mirror variable (`embed::free_aliases`), and a `Copy` node
/// of a resume binds the version of a part of the time of the operation
/// (`embed::frame_copy_binds`, `Retry::part_versions`, program 387): 1190,
/// 755 of them with the same reason. A reference in a part of a local (a
/// field or a tuple field) that a call gives to a `multi` callee gets the
/// variable "the copy of the frame that `f` runs" (`Holders::refs_at`,
/// program 410). The mirror sees the reference, and the checker rejects 13
/// more programs (they hold the reference across the re-entry): 1100, 697
/// of them with the same reason. The descent into an `Rc` object for
/// the copy of the frame of a callee borrows through the handle when the
/// handle place is a wildcard group (`rc_place`), the re-entry of a call
/// gives its argument a borrow through the handle (`reentry_value`), and
/// a maker that captures more versions of a part captures their join
/// (`part_joins`, program 388): 899, 507 of them with the same reason.
/// A clause that no perform runs gets a captured reference that it gives a
/// new value as a parameter, a write of a part with no later read binds
/// nothing (`Retry::unread`), the copy of the frame of a callee below a
/// parameter borrows from the parameter (`embed::base_chain`), a mirror with
/// only `Gen` errors gets each invalidation (`embed::only_gen_errors`), and
/// the copy of the frame that holds a part of a loop gets a borrow after a
/// node that runs no code (`Retry::idle_frames`, program 444): 666.
/// A closure that no code can run runs no clause (`factgen::unrun`, program
/// 533): 681. No proof is lost. The gap gets 16 bodies of 13 programs that
/// the checker refused before (W0708 for the program, or for the function
/// with "the body has no full facts"), so those bodies had no proof. Now
/// the checker accepts the functions, and the oracle finds no fault. Their
/// reasons: "a kill that is not a binding or the end of a version" (14),
/// "a result node with more than one edge into it" (1) and "no version fits
/// the binding" (1). One body (`g5918`) leaves the gap.
/// A `Copy` node binds the version of a part that the copy of the frame
/// copies, also when more versions hold its groups
/// (`embed::copied_version`), and a read of the version at a join of
/// versions does not stop that binding (`embed::joint_reads`, program
/// 535): 650, 459 of them with the same reason.
const GAP_BODIES: usize = 650;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_copied_frames_does_not_grow() {
    let gap = seeded::gap("COPIED_REFS", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the copied frames changes: {gap}, at most {GAP_BODIES}"
    );
}

/// Correct functions with a new value of a reference of a copied frame. Each
/// body has a proof (`embed::frame_copy_binds`, program 377).
const CORRECT: &str = r"
effect Choice { multi fn pick() -> bool }

// Clean: the change is before the operation.
fn changed_before(v: &Vec<u64>, q: &u64) / mut(v), Choice {
    let h = &v[0]
    print(h)
    v.push(1)
    h = &v[0]
    if pick() {
        h = q
        print(h)
    } else {
        print(h)
    }
}

// Clean: each copy has a list of its own.
fn own_list(q: &u64) / Choice {
    let v = [4]
    let h = &v[0]
    if pick() {
        v.push(1)
        h = q
        print(h)
    } else {
        print(h)
    }
}

// Clean: the change is after the `handle`, and the next turn of the loop
// starts again.
fn after_the_handle(v: &Vec<u64>, q: &u64) / mut(v) {
    for i in 0..2 {
        handle Choice { fn pick() {
            resume(true)
            resume(false)
        } } in {
            let h = &v[0]
            if pick() {
                h = q
                print(h)
            } else {
                print(h)
            }
        }
        v.push(1)
    }
}

// Clean: each run of the closure body has a list of its own.
fn closure_list(z: &u64) {
    handle Choice { fn pick() {
        resume(true)
        resume(false)
    } } in {
        let f = || {
            let v = [4]
            let r = &v[0]
            if pick() {
                v.push(1)
                r = z
            }
            print(r)
        }
        f()
    }
}

fn main() {
    let u = [8]
    let v = [6]
    after_the_handle(&v, &u[0])
    closure_list(&u[0])
    handle Choice { fn pick() {
        resume(true)
        resume(false)
    } } in {
        own_list(&u[0])
        changed_before(&v, &u[0])
    }
}
";

#[test]
fn a_correct_program_has_no_error() {
    let path = differential::dir("copied_refs").join("correct.wf");
    std::fs::write(&path, CORRECT).unwrap();
    let (pkg, checked) = differential::check(&path);
    assert_eq!(differential::check_text(&pkg, &checked), "");
    assert!(!differential::faults(&pkg, &checked));
    assert_eq!(differential::gap_of(&checked), Vec::<String>::new());
}

/// The head of the programs of [`part_program`].
const PART_HEAD: &str = r"effect C { multi fn pick() -> bool }
struct H<T> { r: T, n: u64 }
fn askg<T>(x: T) -> T / C { if pick() { x } else { x } }
fn ask2<T>(x: T, y: u64) -> T / C { if pick() { print(y) }
x }
";

/// The holders of a reference `@e` and the part that holds it. The part is
/// a whole local, a field, a field of a field, a tuple field, a field of a
/// tuple field, or a field of a struct in a struct.
const PARTS: &[(&str, &str)] = &[
    ("let h = @e", "h"),
    ("let h = H { r: @e, n: 1 }", "h.r"),
    ("let h = H { r: H { r: @e, n: 2 }, n: 1 }", "h.r.r"),
    ("let h = (@e, 1)", "h.0"),
    ("let h = (1, (2, @e))", "h.1.1"),
    ("let h = (H { r: @e, n: 2 }, 1)", "h.0.r"),
    (
        "let g = H { r: @e, n: 1 }\nlet h = H { r: g, n: 1 }",
        "h.r.r",
    ),
];

/// A program where a part of a local holds a reference that a call gives to
/// a callee that can resume more than once (the hole of program 410). The
/// copy of the callee frame holds the reference across the re-entry. A
/// change of the list after the call makes the copy invalid.
fn part_program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let (holder, part) = rng.pick(PARTS);
    let e = rng.pick(&["&v[0]", "&v[0]", "&z[0]", "q"]);
    let call = match rng.below(3) {
        0 => format!("{part} = askg({part})"),
        1 => format!("{part} = ask2({part}, 4)"),
        _ => format!("let y = askg({part})\nprint(y)"),
    };
    let change = rng.pick(&[
        "v = [9]",
        "v.clear()",
        "v.pop()",
        "v.push(3)",
        "print(v.len())",
        "z.clear()",
    ]);
    let body = if rng.chance(30) {
        format!("if pick() {{\n{call}\n}}\nprint({part})\n{change}")
    } else {
        format!("{call}\nprint({part})\n{change}")
    };
    let pick = rng.pick(PICKS);
    let mut src = PART_HEAD.to_string();
    writeln!(
        src,
        "fn main() {{\nlet z = [5]\nlet v = [6]\nlet u = [8]\nlet o = &z[0]\nlet q = &u[0]\nhandle C {{ fn pick() {{ {pick} }} }} in {{\n{}\n{body}\n}}\nprint(o)\n}}",
        holder.replace("@e", e)
    )
    .unwrap();
    (src, part.to_string())
}

/// The cases of [`part_program`] and their outcomes.
fn part_outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("COPIED_PARTS", 600, part_program))
}

#[test]
fn a_fault_through_a_part_in_a_copied_frame_is_an_error() {
    assert_faults("COPIED_PARTS", part_outcomes());
}

/// The most bodies of the cases of [`part_program`] in the soundness gap, at
/// the last count. Before the fix of program 410, the copy of the frame had
/// no variable for a part, 75 cases read a freed cell, and the gap was 200.
const PART_GAP_BODIES: usize = 0;

#[test]
fn the_proof_gap_of_the_copied_parts_does_not_grow() {
    let gap = seeded::gap("COPIED_PARTS", part_outcomes());
    assert_eq!(
        gap, PART_GAP_BODIES,
        "the soundness gap of the copied parts changes: {gap}, at most {PART_GAP_BODIES}"
    );
}
