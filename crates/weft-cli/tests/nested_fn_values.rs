//! A generated differential test of the checker for functions that give back
//! functions (`fn() -> fn()`).
//!
//! A run of such a function uses up what it owns, and its result can own the
//! rest. A program makes closures of one to three levels, runs them, gives
//! them to generic functions, captures them in other closures and stores what
//! they give back in lists and structs. The innermost closures use up a linear
//! value, use up a vector, change a vector or read a reference. So a program
//! can lose a linear value (W0601), run a `once` closure two times (W0302 and
//! W0502), or change a vector while a reference points into it (W0301).
//!
//! Each program where the oracle finds a fault must have a checker error, and
//! the fact oracle must accept each program that the checker accepts
//! (`differential/seeded.rs`). `NESTED_FN_VALUES_FROM` and
//! `NESTED_FN_VALUES_COUNT` select other seeds, `NESTED_FN_VALUES_FP=1` prints
//! each false positive, and `NESTED_FN_VALUES_GAP=1` prints each body of the
//! proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 8_000;

/// The functions of each program.
const HEAD: &str = r"linear struct Tx { id: u64 }
struct S { cb: fn() }
struct P { a: fn(), b: fn() -> fn() }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn commit(t: Tx) { let Tx(i) = t; print(i) }
fn total(v: Vec<u64>) { print(v.len()) }
fn id<T>(x: T) -> T { x }
fn run<T>(f: fn() -> T) -> T { f() }
fn runc(f: fn() -> fn()) -> fn() { f() }
fn wrap<T>(f: fn() -> T) -> fn() -> T { || f() }
fn pair<T>(f: fn() -> T) -> (T, u64) { (f(), 1) }
fn ends(f: fn() -> fn()) -> fn() { || { f(); () } }
fn inn(f: fn()) -> fn() -> fn() { || f }
fn both<T>(f: fn() -> T, g: fn()) -> T { g(); f() }
fn put<T>(v: &Vec<T>, f: fn() -> T) / mut(v) { v.push(f()) }
fn put_in<T>(v: &Vec<T>, f: fn() -> T) / mut(v) { let g = || f(); v.push(g()) }
fn put_of<T>(v: &Vec<T>, fs: &Vec<fn() -> T>) / mut(v) { let f = fs[0]; v.push(f()) }
fn put_fn(v: &Vec<fn()>, f: fn() -> fn()) / mut(v) { v.push(f()) }
";

/// The type of a variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    /// A linear value.
    Tx,
    /// A function whose result has so many levels of functions, plus one.
    Fn(u8),
}

/// The variables that the next code can use up.
type Vars = Vec<(String, Ty)>;

struct Gen {
    r: Rng,
    names: u32,
    /// How many of 100 innermost closures do more than to print.
    effects: usize,
}

impl Gen {
    fn name(&mut self) -> String {
        self.names += 1;
        format!("x{}", self.names)
    }

    /// Takes a variable of type `t` out of `vars`.
    fn take(&mut self, vars: &mut Vars, t: Ty) -> Option<String> {
        let at: Vec<usize> = (0..vars.len()).filter(|&i| vars[i].1 == t).collect();
        (!at.is_empty()).then(|| {
            let i = self.r.pick(&at);
            vars.remove(i).0
        })
    }

    /// The end of a closure of one level.
    ///
    /// It reads no plain variable. Program 363 of the corpus has the runs of
    /// a closure from a result that read one (`|| { a(); print(n) }` where
    /// `a` reads `n` too): before, the facts left out the read of `n` there.
    fn end(&mut self) -> String {
        let all = if self.r.chance(self.effects) {
            [
                "m.push(9)",
                "print(old)",
                "{ total(o); () }",
                "{ m.push(7); print(m.len()) }",
            ]
        } else {
            ["()", "print(1)", "()", "()"]
        };
        self.r.pick(&all).to_string()
    }

    /// A closure literal of `levels` levels. It can use up some of `vars`.
    fn literal(&mut self, vars: &mut Vars, levels: u8, depth: u8) -> String {
        let mut body = Vec::new();
        if self.r.chance(70) {
            if let Some(t) = self.take(vars, Ty::Tx) {
                let x = self.name();
                body.push(if self.r.chance(90) {
                    format!("commit({t})")
                } else {
                    format!("let {x} = {t}")
                });
            }
        }
        for (percent, t) in [(20, Ty::Fn(1)), (12, Ty::Fn(2))] {
            if self.r.chance(percent) {
                if let Some(f) = self.take(vars, t) {
                    body.push(format!("{f}(); ()"));
                }
            }
        }
        body.push(if levels == 1 {
            self.end()
        } else {
            self.value(vars, levels - 1, depth + 1)
        });
        if body.len() == 1 {
            format!("|| {}", body[0])
        } else {
            format!("|| {{ {} }}", body.join("; "))
        }
    }

    /// A function value of `levels` levels.
    fn value(&mut self, vars: &mut Vars, levels: u8, depth: u8) -> String {
        let how = self.r.below(100);
        if how < 30 {
            if let Some(x) = self.take(vars, Ty::Fn(levels)) {
                return x;
            }
        }
        if how < 75 && levels < 3 {
            if let Some(f) = self.take(vars, Ty::Fn(levels + 1)) {
                return self.result(vars, &f, levels);
            }
        }
        if how < 85 {
            if let Some(x) = self.take(vars, Ty::Fn(levels)) {
                let by = if levels > 1 { "wrap" } else { "id" };
                return format!("{}({x})", self.r.pick(&[by, "id"]));
            }
        }
        if how < 92 && levels == 2 {
            if let Some(x) = self.take(vars, Ty::Fn(1)) {
                return format!("inn({x})");
            }
        }
        if depth > 3 {
            return format!("{}()", "|| ".repeat(levels.into()));
        }
        self.literal(vars, levels, depth)
    }

    /// The result of a run of `f`, a function value of `levels` levels.
    fn result(&mut self, vars: &mut Vars, f: &str, levels: u8) -> String {
        match self.r.below(20) {
            0..=8 => format!("{f}()"),
            9..=12 => format!("run({f})"),
            13 | 14 if levels == 1 => format!("runc({f})"),
            15 if levels == 1 => format!("ends({f})"),
            16 | 17 => match self.take(vars, Ty::Fn(1)) {
                Some(g) => format!("both({f}, {g})"),
                None => format!("run({f})"),
            },
            _ => format!("run(id({f}))"),
        }
    }

    /// Statements that put the result of `f` into a list and use the list.
    fn list(&mut self, f: &str) -> Vec<String> {
        let v = self.name();
        let start = self.r.pick(&["[]", "[]", "[|| ()]"]);
        let mut out = vec![format!("let {v}: Vec<fn()> = {start}")];
        out.push(match self.r.below(4) {
            0 => format!("put(&{v}, {f})"),
            1 => format!("put_in(&{v}, {f})"),
            2 => format!("put_fn(&{v}, {f})"),
            _ => {
                let w = self.name();
                format!("let {w} = [{f}]; put_of(&{v}, &{w})")
            }
        });
        let (a, b) = (self.name(), self.name());
        out.push(match self.r.below(5) {
            0 => format!("match {v}.pop() {{ Some(f) => f(), None => () }}"),
            1 => format!("match {v}.pop() {{ Some(f) => (), None => () }}"),
            2 => format!("let {a} = {v}[0]; {a}()"),
            3 => format!("let {a} = {v}[0]; {a}(); let {b} = {v}[0]; {b}()"),
            _ => {
                let one = format!("match {v}.pop() {{ Some(f) => f(), None => () }}");
                format!("{one}; {one}")
            }
        });
        out
    }

    /// Some statements. A new variable goes into `vars`.
    fn stmt(&mut self, vars: &mut Vars) -> Vec<String> {
        let levels = self.r.pick(&[1, 1, 2, 2, 3]);
        let how = self.r.below(100);
        let (x, y) = (self.name(), self.name());
        match how {
            62..=79 => {
                let Some(f) = self.take(vars, Ty::Fn(2)) else {
                    return Vec::new();
                };
                if how >= 70 {
                    return self.list(&f);
                }
                vars.push((x.clone(), Ty::Fn(1)));
                vec![format!("let ({x}, {y}) = pair({f})")]
            }
            80..=83 => {
                let e = self.value(vars, 1, 0);
                vars.push((x.clone(), Ty::Fn(1)));
                vec![format!("let {y} = S {{ cb: {e} }}; let S({x}) = {y}")]
            }
            84..=87 => {
                let (a, b) = (self.value(vars, 1, 0), self.value(vars, 2, 0));
                vars.extend([(x.clone(), Ty::Fn(1)), (y.clone(), Ty::Fn(2))]);
                vec![format!("let P({x}, {y}) = P {{ a: {a}, b: {b} }}")]
            }
            88..=93 => {
                let e = self.value(vars, levels, 0);
                let start = format!("{}()", "|| ".repeat(levels.into()));
                vars.push((x.clone(), Ty::Fn(levels)));
                vec![
                    format!("let {x} = {start}"),
                    format!("let {y} = || {{ {x} = {e} }}; {y}()"),
                ]
            }
            94.. => {
                let a = self.value(&mut vars.clone(), levels, 0);
                let b = self.value(vars, levels, 0);
                vars.push((x.clone(), Ty::Fn(levels)));
                vec![format!("let {x} = if k {{ {a} }} else {{ {b} }}")]
            }
            _ => {
                let e = self.value(vars, levels, 0);
                vars.push((x.clone(), Ty::Fn(levels)));
                vec![format!("let {x} = {e}")]
            }
        }
    }
}

/// The program of `seed`, and its kind for the report.
fn program(seed: u64) -> (String, String) {
    let mut r = Rng(seed);
    let drops = r.pick(&[0, 10, 30, 60]);
    let effects = r.pick(&[0, 50, 80]);
    let linear = if r.chance(60) { 1 + r.below(2) } else { 0 };
    let mut g = Gen {
        r,
        names: 0,
        effects,
    };
    let mut vars = Vars::new();
    let mut body = vec!["let m = [1]; let o = [2]".to_string()];
    body.push("let first = [3]; let old = &first[0]".to_string());
    for i in 0..linear {
        body.push(format!("let t{i} = begin({i})"));
        vars.push((format!("t{i}"), Ty::Tx));
    }
    let levels = g.r.pick(&[2, 2, 3]);
    let f = g.literal(&mut vars, levels, 0);
    body.push(format!("let f = {f}"));
    vars.push(("f".to_string(), Ty::Fn(levels)));
    let mut refs = Vec::new();
    for i in 0..=g.r.below(5) {
        if effects > 0 {
            if g.r.chance(25) {
                body.push(format!("let r{i} = &m[0]"));
                refs.push(format!("print(r{i})"));
            }
            if !refs.is_empty() && g.r.chance(30) {
                body.push(g.r.pick(&refs));
            }
            if g.r.chance(8) {
                body.push("first.push(4)".to_string());
            }
        }
        body.extend(g.stmt(&mut vars));
    }
    // The most values that are left run, with each level.
    for (x, t) in vars {
        if g.r.chance(drops) {
            continue;
        }
        let Ty::Fn(levels) = t else {
            body.push(format!("commit({x})"));
            continue;
        };
        let mut at = x;
        for _ in 1..levels {
            let y = g.name();
            body.push(format!("let {y} = {at}()"));
            at = y;
        }
        if levels == 1 || !g.r.chance(drops) {
            body.push(format!("{at}()"));
        }
    }
    if !refs.is_empty() && g.r.chance(60) {
        body.push(g.r.pick(&refs));
    }
    let k = g.r.pick(&["true", "false"]);
    let src = format!(
        "{HEAD}fn case(k: bool) {{\n    {}; ()\n}}\nfn main() {{ case({k}) }}\n",
        body.join("; ")
    );
    let kind = format!(
        "{}{}",
        if linear > 0 { "linear" } else { "plain" },
        if effects > 0 { " effects" } else { "" }
    );
    (src.replace("; ", "\n    "), kind)
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("NESTED_FN_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_a_function_that_gives_back_a_function_is_an_error() {
    seeded::assert_sound("NESTED_FN_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
/// The function values of calls and scopes in the mirror (PR #402) close
/// 43 bodies: 516. Program 305 (PR #399) adds 3: 519. The closure values
/// that a run of another body gives a new value (`foreign_clo_binds`) and the
/// aggregates of aggregates of closures (`closure_temp`) close more: 313.
/// More mirror glue (the bindings that a run of another body
/// gives, merged captures, joins of kept values and task results, and a
/// refinement check in each retry) closes more: 231. The retries of the
/// last carried values (`carrier_values`) close 2 more: 229.
/// The retries of the enum payloads (unread versions, operands with no
/// place, closure values with references, wider copies, values with no
/// reference, and the check of B1rc in each retry) close 135 more: 94.
/// The versions of enum values with other places (program 371) close
/// 7 more: 87.
/// The copies of the frames and the versions of a part in more shapes
/// (program 444) close 3 more: 84.
const GAP_BODIES: usize = 86;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_nested_functions_does_not_grow() {
    let gap = seeded::gap("NESTED_FN_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the nested functions changes: {gap}, at most {GAP_BODIES}"
    );
}
