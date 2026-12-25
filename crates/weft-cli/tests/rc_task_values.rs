//! A generated differential test of the checker for `rc` objects that tasks
//! share.
//!
//! `main` has some handles of the objects of one type: locals, elements of a
//! list and a field. Two handles can be of one object. The program changes and
//! reads the objects in tasks, in closures, in loops, in clauses of handlers,
//! in helper functions and in generated functions that get handles,
//! references into an object and function values. The task of a function can
//! read an object while the function runs a value that changes the object: no
//! argument of the call has that place (`templates::during_check`).
//!
//! Each program where the oracle finds a race or a read of a freed cell must
//! have a checker error, and the fact oracle must accept each program that the
//! checker accepts (`differential/seeded.rs`). Each accepted program runs with
//! three seeds of the scheduler. `RC_TASK_VALUES_FROM`, `RC_TASK_VALUES_COUNT`
//! and `RC_TASK_VALUES_SEEDS` select other programs and seeds, and
//! `RC_TASK_VALUES_FP=1` prints each false positive.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 8_000;

/// The number of the scheduler seeds of an accepted program.
const SEEDS: u64 = 3;

/// The functions of each program.
const HEAD: &str = r"struct N { v: Vec<u64>, n: u64 }
struct H { h: Rc<N>, k: u64 }
effect Op { fn op() }
effect Get { fn get() -> Rc<N> }
fn new(n: u64) -> Rc<N> { Rc.new(N { v: [n, 2], n: n }) }
fn cl(x: Rc<N>) -> Rc<N> { x.clone() }
fn at(x: &Rc<N>) -> &u64 in N.v[] { &x.v[0] }
fn apply(f: fn()) { f() }
fn twice(f: fn()) { f(); f() }
fn mk(f: fn()) -> fn() { || f() }
fn bg(f: fn()) / async { scope { s => s.spawn(f); () } }
fn with(x: Rc<N>, f: fn(Rc<N>)) { f(x) }
fn both(f: fn(), g: fn()) / async { scope { s => s.spawn(f); g() } }
";

/// The type of a variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    /// `Rc<N>`.
    Handle,
    /// `&Rc<N>`.
    HandleRef,
    /// A local `Vec<Rc<N>>`.
    List,
    /// `&Vec<Rc<N>>`.
    ListRef,
    /// A local `H`.
    Field,
    /// `&H`.
    FieldRef,
    /// `&u64`, into an object.
    Ref,
    /// `fn()`.
    Fn,
    /// `fn() -> Rc<N>`.
    Gives,
    /// `fn(Rc<N>)`.
    Takes,
}

impl Ty {
    /// The text of the type of a parameter.
    const fn text(self) -> &'static str {
        match self {
            Self::Handle => "Rc<N>",
            Self::HandleRef => "&Rc<N>",
            Self::List | Self::ListRef => "&Vec<Rc<N>>",
            Self::Field | Self::FieldRef => "&H",
            Self::Ref => "&u64",
            Self::Fn => "fn()",
            Self::Gives => "fn() -> Rc<N>",
            Self::Takes => "fn(Rc<N>)",
        }
    }
}

/// A variable: the name, the type, and true if the code can give it a new
/// value.
type Var = (String, Ty, bool);

struct Gen {
    r: Rng,
    names: u32,
    /// The generated functions with the types of their parameters.
    fns: Vec<(String, Vec<Ty>)>,
}

impl Gen {
    fn name(&mut self, start: &str) -> String {
        self.names += 1;
        format!("{start}{}", self.names)
    }

    /// One of the variables with a type of `ts`.
    fn var(&mut self, vars: &[Var], ts: &[Ty]) -> Option<String> {
        let all: Vec<&String> = vars
            .iter()
            .filter(|(_, t, _)| ts.contains(t))
            .map(|(x, _, _)| x)
            .collect();
        (!all.is_empty()).then(|| self.r.pick(&all).clone())
    }

    /// The place of a handle.
    fn handle(&mut self, vars: &[Var]) -> Option<String> {
        let mut all = Vec::new();
        for (x, t, _) in vars {
            match t {
                Ty::Handle | Ty::HandleRef => all.extend([x.clone(), x.clone(), x.clone()]),
                Ty::List | Ty::ListRef => all.extend([format!("{x}[0]"), format!("{x}[1]")]),
                Ty::Field | Ty::FieldRef => all.push(format!("{x}.h")),
                _ => {}
            }
        }
        (!all.is_empty()).then(|| self.r.pick(&all))
    }

    /// A handle that the code owns.
    fn owned(&mut self, vars: &[Var]) -> String {
        let h = self.handle(vars);
        match (self.r.below(100), h) {
            (0..=59, Some(h)) => format!("{h}.clone()"),
            (60..=69, Some(h)) => format!("cl({h}.clone())"),
            (70..=79, h) => match (self.var(vars, &[Ty::Gives]), h) {
                (Some(f), _) => format!("{f}()"),
                (None, Some(h)) => format!("{h}.clone()"),
                (None, None) => "new(5)".to_string(),
            },
            (90.., _) => {
                let own: Vec<Var> = vars.iter().filter(|x| x.2).cloned().collect();
                self.var(&own, &[Ty::Handle])
                    .unwrap_or_else(|| "new(8)".to_string())
            }
            _ => "new(7)".to_string(),
        }
    }

    /// A read or a change of an object, or a run of a value.
    fn access(&mut self, vars: &[Var]) -> String {
        if self.r.chance(30) {
            if let Some(q) = self.var(vars, &[Ty::Ref]) {
                return format!("print({q})");
            }
        }
        if self.r.chance(25) {
            if let Some(f) = self.var(vars, &[Ty::Fn]) {
                return format!("{f}()");
            }
        }
        let Some(x) = self.handle(vars) else {
            return "print(0)".to_string();
        };
        if self.r.chance(45) {
            let all = [
                ".n += 1",
                ".v.push(1)",
                ".v.push(1)",
                ".v[0] += 1",
                ".v = [5, 6]",
            ];
            return format!("{x}{}", self.r.pick(&all));
        }
        match self.r.below(4) {
            0 => format!("print({x}.n)"),
            1 => format!("print({x}.v[0])"),
            2 => format!("print({x}.v.len())"),
            _ => {
                let body = if self.r.chance(40) {
                    self.access(vars)
                } else {
                    "print(e)".to_string()
                };
                format!("for e in {x}.v {{ {body} }}")
            }
        }
    }

    /// A new value for a variable that holds a handle.
    fn rebind(&mut self, vars: &[Var]) -> String {
        let own: Vec<Var> = vars.iter().filter(|x| x.2).cloned().collect();
        let some = [Ty::Handle, Ty::Handle, Ty::List, Ty::Field];
        let t = self.r.pick(&some);
        let Some(x) = self.var(&own, &[t]) else {
            return self.access(vars);
        };
        let e = self.owned(vars);
        match (t, self.r.below(3)) {
            (Ty::List, 0) => format!("{x}[0] = {e}"),
            (Ty::List, 1) => format!("{x}.push({e})"),
            (Ty::List, _) => format!("{x} = [new(4), new(5)]"),
            (Ty::Field, 0 | 1) => format!("{x}.h = {e}"),
            (Ty::Field, _) => format!("{x} = H {{ h: new(6), k: 1 }}"),
            _ => format!("{x} = {e}"),
        }
    }

    /// A function value: a variable or a closure literal.
    fn value(&mut self, vars: &[Var], depth: u8, scopes: &[String]) -> String {
        if self.r.chance(25) {
            if let Some(f) = self.var(vars, &[Ty::Fn]) {
                return match self.r.below(3) {
                    0 => f,
                    1 => format!("|| {f}()"),
                    _ => format!("mk({f})"),
                };
            }
        }
        let n = self.r.pick(&[1, 1, 2]);
        format!("|| {{ {}; () }}", self.block(vars, depth, scopes, n))
    }

    /// `n` statements.
    fn block(&mut self, vars: &[Var], depth: u8, scopes: &[String], n: usize) -> String {
        let mut vars = vars.to_vec();
        let all: Vec<String> = (0..n)
            .map(|_| self.stmt(&mut vars, depth, scopes))
            .collect();
        all.join("; ")
    }

    /// A variable with a reference into an object, or to a handle.
    fn reference(&mut self, vars: &mut Vec<Var>) -> String {
        let Some(h) = self.handle(vars) else {
            return self.access(vars);
        };
        let q = self.name("q");
        let (t, e) = match self.r.below(10) {
            0..=4 => (Ty::Ref, format!("&{h}.v[0]")),
            5 => (Ty::Ref, format!("at(&{h})")),
            6 => (Ty::Ref, format!("&{h}.n")),
            _ => (Ty::HandleRef, format!("&{h}")),
        };
        vars.push((q.clone(), t, false));
        format!("let {q} = {e}")
    }

    /// A task of an open scope, with a `join` in some cases.
    fn spawn(&mut self, vars: &mut Vec<Var>, depth: u8, scopes: &[String]) -> String {
        let s = self.r.pick(scopes);
        let inside = if self.r.chance(20) { scopes } else { &[] };
        let f = self.value(vars, depth, inside);
        let how = self.r.below(100);
        if how < 50 {
            return format!("{s}.spawn({f})");
        }
        let t = self.name("t");
        let act = self.access(vars);
        if how < 60 {
            let x = self.name("r");
            let e = self.owned(vars);
            vars.push((x.clone(), Ty::Handle, false));
            return format!(
                "let {t} = {s}.spawn(|| {{ print(2); {e} }}); {act}; let {x} = {t}.join()"
            );
        }
        if how < 84 {
            format!("let {t} = {s}.spawn({f}); {act}; {t}.join()")
        } else {
            format!("let {t} = {s}.spawn({f}); {t}.join(); {act}")
        }
    }

    /// The arguments of a call of a generated function, if the variables have
    /// them.
    fn args(&mut self, sig: &[Ty], vars: &[Var], depth: u8) -> Option<String> {
        let mut out = Vec::new();
        for &t in sig {
            let depth = depth.saturating_sub(1);
            out.push(match t {
                Ty::Handle => self.owned(vars),
                Ty::Fn => self.value(vars, depth, &[]),
                Ty::Gives => format!("|| {}", self.owned(vars)),
                Ty::Takes => {
                    let z = self.name("z");
                    let mut inner = vars.to_vec();
                    inner.push((z.clone(), Ty::Handle, false));
                    format!("|{z}| {{ {}; () }}", self.block(&inner, 0, &[], 1))
                }
                Ty::List | Ty::ListRef => match self.var(vars, &[Ty::List]) {
                    Some(x) => format!("&{x}"),
                    None => self.var(vars, &[Ty::ListRef])?,
                },
                Ty::Field | Ty::FieldRef => match self.var(vars, &[Ty::Field]) {
                    Some(x) => format!("&{x}"),
                    None => self.var(vars, &[Ty::FieldRef])?,
                },
                Ty::HandleRef => match self.var(vars, &[Ty::HandleRef]) {
                    Some(x) => x,
                    None => format!("&{}", self.handle(vars)?),
                },
                Ty::Ref => match self.var(vars, &[Ty::Ref]) {
                    Some(x) => x,
                    None => format!("&{}.v[0]", self.handle(vars)?),
                },
            });
        }
        Some(out.join(", "))
    }

    /// A `handle` whose clause uses an object or gives a handle.
    fn handler(&mut self, vars: &[Var], depth: u8, scopes: &[String]) -> String {
        if self.r.chance(45) {
            let x = self.name("r");
            let e = self.owned(vars);
            let mut inner = vars.to_vec();
            inner.push((x.clone(), Ty::Handle, false));
            let body = self.block(&inner, depth, scopes, 2);
            return format!(
                "handle Get {{ fn get() {{ resume({e}); () }} }} in {{ let {x} = get(); {body}; () }}"
            );
        }
        let (a, b, c) = (self.access(vars), self.access(vars), self.access(vars));
        let body = self.block(vars, depth, scopes, 1);
        format!("handle Op {{ fn op() {{ {a}; resume(()); {b} }} }} in {{ {body}; op(); {c} }}")
    }

    /// One statement. A new variable goes into `vars`.
    fn stmt(&mut self, vars: &mut Vec<Var>, depth: u8, scopes: &[String]) -> String {
        let how = self.r.below(100);
        if depth == 0 || how < 20 {
            return if self.r.chance(75) {
                self.access(vars)
            } else {
                self.rebind(vars)
            };
        }
        let depth = depth - 1;
        match how {
            20..=27 => self.rebind(vars),
            28..=35 => self.reference(vars),
            36..=41 => {
                let x = self.name("r");
                let e = self.owned(vars);
                vars.push((x.clone(), Ty::Handle, true));
                format!("let {x} = {e}")
            }
            42..=57 if !scopes.is_empty() => self.spawn(vars, depth, scopes),
            42..=69 => {
                let s = self.name("s");
                let mut inside = scopes.to_vec();
                inside.push(s.clone());
                let n = self.r.pick(&[2, 2, 3]);
                let body = self.block(vars, depth, &inside, n);
                format!("scope {{ {s} => {body}; () }}")
            }
            70..=79 => {
                let fns = self.fns.clone();
                if fns.is_empty() {
                    return self.access(vars);
                }
                let (f, sig) = self.r.pick(&fns);
                match self.args(&sig, vars, depth) {
                    Some(args) => format!("{f}({args})"),
                    None => self.access(vars),
                }
            }
            80..=85 => {
                let f = self.value(vars, depth, &[]);
                match self.r.below(4) {
                    0 => format!("twice({f})"),
                    1 => format!("apply({f})"),
                    2 => format!("bg({f})"),
                    _ => format!("both({f}, {})", self.value(vars, depth, &[])),
                }
            }
            86..=88 => {
                let z = self.name("z");
                let e = self.owned(vars);
                let mut inner = vars.clone();
                inner.push((z.clone(), Ty::Handle, false));
                let body = self.block(&inner, depth, scopes, 2);
                format!("with({e}, |{z}| {{ {body}; () }})")
            }
            89..=92 => {
                let g = self.name("g");
                let f = self.value(vars, depth, &[]);
                vars.push((g.clone(), Ty::Fn, false));
                format!("let {g} = {f}")
            }
            _ => self.handler(vars, depth, scopes),
        }
    }

    /// A generated function.
    fn function(&mut self) -> String {
        let types = [
            Ty::Handle,
            Ty::Handle,
            Ty::ListRef,
            Ty::FieldRef,
            Ty::Fn,
            Ty::Fn,
            Ty::Ref,
            Ty::HandleRef,
            Ty::Gives,
            Ty::Takes,
        ];
        let sig: Vec<Ty> = (0..self.r.pick(&[1, 2, 2, 3]))
            .map(|_| self.r.pick(&types))
            .collect();
        let vars: Vec<Var> = sig.iter().map(|&t| (self.name("p"), t, false)).collect();
        let n = self.r.pick(&[1, 2, 2]);
        let mut body = vec![self.block(&vars, 2, &[], n)];
        for (x, _, _) in vars.iter().filter(|x| x.1 == Ty::Takes) {
            let e = self.owned(&vars);
            body.push(format!("{x}({e})"));
        }
        let f = self.name("go");
        let params: Vec<String> = vars
            .iter()
            .map(|(x, t, _)| format!("{x}: {}", t.text()))
            .collect();
        self.fns.push((f.clone(), sig));
        format!(
            "fn {f}({}) / mut(N), async {{\n    {}; ()\n}}\n",
            params.join(", "),
            body.join("; ")
        )
    }
}

/// The program of `seed`, and its kind for the report.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        r: Rng(seed),
        names: 0,
        fns: Vec::new(),
    };
    let fns: String = (0..g.r.pick(&[1, 2, 2, 3])).map(|_| g.function()).collect();
    let mut vars: Vec<Var> = vec![
        ("a".to_string(), Ty::Handle, true),
        ("b".to_string(), Ty::Handle, true),
    ];
    let mut body = vec![
        "let a = new(1)".to_string(),
        format!(
            "let b = {}",
            g.r.pick(&["a.clone()", "a.clone()", "new(2)"])
        ),
    ];
    if g.r.chance(50) {
        let x = g.r.pick(&["b.clone()", "new(3)"]);
        body.push(format!("let c = [a.clone(), {x}]"));
        vars.push(("c".to_string(), Ty::List, true));
    }
    if g.r.chance(50) {
        let x = g.r.pick(&["a", "b"]);
        body.push(format!("let h = H {{ h: {x}.clone(), k: 0 }}"));
        vars.push(("h".to_string(), Ty::Field, true));
    }
    let kind = ["two handles", "a list or a field", "a list and a field"][vars.len() - 2];
    for _ in 0..g.r.pick(&[2, 3, 3, 4]) {
        body.push(g.stmt(&mut vars, 3, &[]));
    }
    let src = format!(
        "{HEAD}{fns}fn main() / mut(N), async {{\n    {}; ()\n}}\n",
        body.join("; ")
    );
    (src.replace("; ", "\n    "), kind.to_string())
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes_with("RC_TASK_VALUES", COUNT, SEEDS, program))
}

#[test]
fn each_fault_of_a_shared_object_is_an_error() {
    seeded::assert_sound("RC_TASK_VALUES", outcomes());
}
