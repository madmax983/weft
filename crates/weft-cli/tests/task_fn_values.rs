//! A generated differential test of the checker for function parameters that
//! run in tasks.
//!
//! A function `go` gets one or two function values, and runs them in tasks:
//! in nested `scope` and `fork` blocks, through closures that start a task in
//! an outer scope, through closures that get a function as a parameter,
//! through helper functions, and in the clauses of a handler. The caller gives
//! values that read or change the parts of a vector that `split_mut` makes,
//! or a list. `go` does not know what the values access: its summary must say
//! which of them can run at the same time (`TaskHow`), so that the call of
//! `go` gives W0405, W0403 or W0312.
//!
//! Each program where the oracle finds a race must have a checker error, and
//! the fact oracle must accept each program that the checker accepts
//! (`differential/seeded.rs`). Each accepted program runs with three seeds of
//! the scheduler. `TASK_FN_VALUES_FROM`, `TASK_FN_VALUES_COUNT` and
//! `TASK_FN_VALUES_SEEDS` select other programs and seeds, and
//! `TASK_FN_VALUES_FP=1` prints each false positive.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 8_000;

/// The number of the scheduler seeds of an accepted program.
const SEEDS: u64 = 3;

/// The functions of each program.
const HEAD: &str = r"effect Op { fn op() }
fn id<T>(x: T) -> T { x }
fn apply(f: fn()) { f() }
fn twice(f: fn()) { f(); f() }
fn seq(f: fn(), g: fn()) { f(); g() }
fn bg(f: fn()) / async { scope { s => s.spawn(f); () } }
fn in2(f: fn()) / par { fork(f, f) }
fn in3(f: fn(), g: fn()) / par { fork(|| f(), || g()) }
fn mid(f: fn(), g: fn()) / async { scope { s => s.spawn(|| f()); g() } }
fn joined(f: fn(), g: fn()) / async { scope { s => let t = s.spawn(|| f()); t.join(); g() } }
fn mk(f: fn()) -> fn() { || f() }
";

/// The type of a variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    /// `fn()`.
    Fn,
    /// A closure that the code calls with no arguments.
    Closure,
    /// A closure with a parameter of type `fn()`.
    Takes,
    /// A unique slice.
    Slice,
}

/// The variables that the next code can use.
type Vars = Vec<(String, Ty)>;

struct Gen {
    r: Rng,
    names: u32,
    /// The program can have handlers.
    handlers: bool,
}

impl Gen {
    fn name(&mut self, start: &str) -> String {
        self.names += 1;
        format!("{start}{}", self.names)
    }

    /// One of the variables of type `t`.
    fn var(&mut self, vars: &Vars, t: Ty) -> Option<String> {
        let all: Vec<&String> = vars
            .iter()
            .filter(|(_, u)| *u == t)
            .map(|(x, _)| x)
            .collect();
        (!all.is_empty()).then(|| self.r.pick(&all).clone())
    }

    /// Code that runs a value or uses a slice.
    fn act(&mut self, vars: &Vars) -> String {
        let how = self.r.below(100);
        let f = self.var(vars, Ty::Fn);
        if how < 35 {
            if let (Some(k), Some(f)) = (self.var(vars, Ty::Takes), &f) {
                return format!("{k}({f})");
            }
        }
        if how < 60 {
            if let Some(k) = self.var(vars, Ty::Closure) {
                return format!("{k}()");
            }
        }
        if how < 90 {
            if let Some(f) = f {
                return format!("{f}()");
            }
        }
        match self.var(vars, Ty::Slice) {
            Some(a) if self.r.chance(50) => format!("{a}[0] += 1"),
            Some(a) => format!("print({a}[0])"),
            None => "print(0)".to_string(),
        }
    }

    /// A function value: a variable or a closure literal.
    fn value(&mut self, vars: &Vars, depth: u8, scopes: &[String]) -> String {
        if self.r.chance(35) {
            if let Some(f) = self.var(vars, Ty::Fn) {
                return f;
            }
        }
        let n = self.r.pick(&[1, 1, 2]);
        format!("|| {{ {}; () }}", self.block(vars, depth, scopes, n))
    }

    /// `n` statements.
    fn block(&mut self, vars: &Vars, depth: u8, scopes: &[String], n: usize) -> String {
        let mut vars = vars.clone();
        let all: Vec<String> = (0..n)
            .map(|_| self.stmt(&mut vars, depth, scopes))
            .collect();
        all.join("; ")
    }

    /// A task of an open scope, with a `join` in some cases.
    fn spawn(&mut self, vars: &Vars, depth: u8, scopes: &[String]) -> String {
        let s = self.r.pick(scopes);
        let inside = if self.r.chance(50) { scopes } else { &[] };
        let f = self.value(vars, depth, inside);
        let how = self.r.below(100);
        if how < 60 {
            return format!("{s}.spawn({f})");
        }
        let t = self.name("t");
        let act = self.act(vars);
        if how < 80 {
            format!("let {t} = {s}.spawn({f}); {t}.join(); {act}")
        } else {
            format!("let {t} = {s}.spawn({f}); {act}; {t}.join()")
        }
    }

    /// A closure in a variable, and a statement after it.
    fn closure(&mut self, vars: &mut Vars, depth: u8, scopes: &[String]) -> String {
        let k = self.name("k");
        let def = if self.r.chance(35) {
            let f = self.name("f");
            let mut inner = vars.clone();
            inner.push((f.clone(), Ty::Fn));
            let n = self.r.pick(&[1, 2]);
            let body = self.block(&inner, depth, scopes, n);
            vars.push((k.clone(), Ty::Takes));
            format!("let {k} = |{f}: fn()| {{ {body}; () }}")
        } else {
            let n = self.r.pick(&[1, 1, 2]);
            let body = self.block(vars, depth, scopes, n);
            let t = self.r.pick(&[Ty::Fn, Ty::Closure]);
            vars.push((k.clone(), t));
            format!("let {k} = || {{ {body}; () }}")
        };
        if self.r.chance(80) {
            let next = self.stmt(vars, depth, scopes);
            format!("{def}; {next}")
        } else {
            def
        }
    }

    /// A call of a helper function.
    fn call(&mut self, vars: &Vars, depth: u8, scopes: &[String]) -> String {
        let one = ["apply", "twice", "bg", "in2"];
        let two = ["in3", "in3", "mid", "mid", "seq", "joined"];
        let f = self.value(vars, depth, scopes);
        if self.r.chance(40) {
            return format!("{}({f})", self.r.pick(&one));
        }
        let g = self.value(vars, depth, scopes);
        format!("{}({f}, {g})", self.r.pick(&two))
    }

    /// One statement. A new variable goes into `vars`.
    fn stmt(&mut self, vars: &mut Vars, depth: u8, scopes: &[String]) -> String {
        let how = self.r.below(100);
        if depth == 0 || how < 28 {
            return self.act(vars);
        }
        let depth = depth - 1;
        match how {
            28..=51 if !scopes.is_empty() => self.spawn(vars, depth, scopes),
            28..=59 => {
                let f = self.value(vars, depth, &[]);
                let g = self.value(vars, depth, &[]);
                format!("fork({f}, {g})")
            }
            60..=69 => {
                let s = self.name("s");
                let mut inside = scopes.to_vec();
                inside.push(s.clone());
                let n = self.r.pick(&[1, 2, 2, 3]);
                let body = self.block(vars, depth, &inside, n);
                format!("scope {{ {s} => {body}; () }}")
            }
            70..=80 => self.closure(vars, depth, scopes),
            81..=88 if self.handlers => {
                let clause = self.block(vars, depth, scopes, 1);
                let end = self.r.pick(&["resume(())", "resume(())", "()"]);
                let body = self.block(vars, depth, scopes, 1);
                let act = self.act(vars);
                format!(
                    "handle Op {{ fn op() {{ {clause}; {end} }} }} in {{ {body}; op(); {act}; () }}"
                )
            }
            95 | 96 => {
                let (Some(f), Some(g)) = (self.var(vars, Ty::Fn), self.var(vars, Ty::Fn)) else {
                    return self.act(vars);
                };
                let x = self.name("m");
                vars.push((x.clone(), Ty::Fn));
                match self.r.below(3) {
                    0 => format!("let {x} = id({f})"),
                    1 => format!("let {x} = mk({f})"),
                    _ => format!("let {x} = if b {{ {f} }} else {{ {g} }}"),
                }
            }
            97.. => format!("if b {{ {} }}", self.block(vars, depth, scopes, 1)),
            _ => self.call(vars, depth, scopes),
        }
    }
}

/// The values that `main` gives to `go`.
const VALUES: [&str; 9] = [
    "|| { l[0] += 1 }",
    "|| { print(l[0]) }",
    "|| { r[0] += 1 }",
    "|| { r[0] += 1 }",
    "|| { print(r[0]) }",
    "|| { u[0] += 1 }",
    "|| { print(w[0]) }",
    "|| { w[0] += 1 }",
    "|| { let n = l[0]; r[0] += n }",
];

/// The program of `seed`, and its kind for the report.
fn program(seed: u64) -> (String, String) {
    let mut r = Rng(seed);
    let handlers = r.chance(40);
    let mut g = Gen {
        r,
        names: 0,
        handlers,
    };
    let mut fns = Vec::new();
    let mut calls = Vec::new();
    for i in 0..g.r.pick(&[1, 1, 2]) {
        let given = g.r.pick(&[1, 2]);
        let slice = g.r.chance(30);
        let mut vars: Vars = ["p", "q"][..given]
            .iter()
            .map(|x| ((*x).to_string(), Ty::Fn))
            .collect();
        let mut params: Vec<String> = vars.iter().map(|(x, _)| format!("{x}: fn()")).collect();
        if slice {
            vars.push(("a".to_string(), Ty::Slice));
            params.push("a: &[u64] @ uniq".to_string());
        }
        let n = g.r.pick(&[1, 1, 2]);
        let body = g.block(&vars, 4, &[], n);
        let row = if body.contains("a[0] += 1") {
            ", mut(a[])"
        } else {
            ""
        };
        fns.push(format!(
            "fn go{i}(b: bool, {}) / par, async{row} {{\n    {body}; ()\n}}\n",
            params.join(", ")
        ));
        for b in ["true", "false"] {
            let mut args = vec![b.to_string()];
            args.extend((0..given).map(|_| g.r.pick(&VALUES).to_string()));
            if slice {
                args.push(g.r.pick(&["l", "r"]).to_string());
            }
            calls.push(format!("go{i}({})", args.join(", ")));
        }
    }
    let src = format!(
        "{HEAD}{fns}fn main() / par, async {{\n    let v: Vec<u64> = [1, 2, 3]; let u: Vec<u64> = [4, 5]\n    \
         let (l, r) = v.split_mut(1); let w = [6]\n    {}; ()\n}}\n",
        calls.join("; "),
        fns = fns.concat()
    );
    let kind = if handlers { "handlers" } else { "tasks" };
    (src.replace("; ", "\n    "), kind.to_string())
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes_with("TASK_FN_VALUES", COUNT, SEEDS, program))
}

#[test]
fn each_race_of_a_function_parameter_is_an_error() {
    seeded::assert_sound("TASK_FN_VALUES", outcomes());
}

/// Each body of an accepted program has a proof (the soundness gap of track
/// P is empty). A program that the checker refuses (W0708) has no components
/// to prove, so it does not count.
#[test]
fn each_accepted_task_of_a_parameter_has_a_proof() {
    let gap: Vec<String> = outcomes()
        .iter()
        .filter(|(_, o)| !o.rejected)
        .flat_map(|(c, o)| o.gap.iter().map(move |b| format!("g{}: {b}", c.seed)))
        .collect();
    assert!(gap.is_empty(), "{} bodies:\n{}", gap.len(), gap.join("\n"));
}
