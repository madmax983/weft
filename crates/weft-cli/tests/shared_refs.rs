//! A differential test of the checker for `@ shared` parameters.
//!
//! `target` gets `@ shared` references into the value `a`. Its random body
//! gives them, and parts of them, to other names, functions, closures, tasks
//! and clauses, and it changes some of these places. `main` compares the data
//! of `a` before and after the call. If the checker accepts the program and
//! the data changed, the checker has a hole (W0402).
//!
//! The function parameters of `target` change only the other value `b`: a
//! function value of a caller can change a place that it gets (ADR 0005).
//!
//! `SHARED_REFS_FROM` and `SHARED_REFS_COUNT` select other seeds.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::{check, check_text, dir, in_parallel, run_error, seeded::Rng};

/// The types and the functions of each program.
const HEAD: &str = r"struct I { m: u64 }
struct S { n: u64, v: Vec<u64>, i: I, o: Option<u64>, e: Vec<I> }
struct K { g: fn() }
effect Op { fn op() }
effect Gv { fn gv() -> &u64 }
fn id<T>(x: T) -> T { x }
fn first<T>(a: T, b: T) -> T { a }
fn call0<T>(f: fn() -> T) -> T { f() }
fn apply(f: fn()) { f() }
fn mk(f: fn()) -> fn() { || f() }
fn wn(x: &S) / mut(x.n) { x.n += 1 }
fn wv(x: &Vec<u64>) / mut(x) { x.push(1) }
fn wi(x: &I) / mut(x.m) { x.m += 1 }
fn wq(x: &u64) / mut(x) { x += 1 }
fn wl(x: &[u64]) / mut(x[]) { x[0] += 1 }
fn wr(x: &S) -> fn() / mut(x.n) { || x.n += 1 }
fn at(x: &S) -> &u64 in x.v[] { &x.v[0] }
fn inn(x: &S) -> &I in x.i { &x.i }
fn bg(f: fn()) / async {
    scope { s =>
        s.spawn(f)
        ()
    }
}
fn dig(x: &S) -> u64 {
    let t = x.n * 100000 + x.i.m * 1000
    for q in x.v[] { t += q * 13 + 10000 }
    for q in x.e[] { t += q.m + 100 }
    match x.o {
        Some(z) => { t += z * 7 },
        None => {},
    }
    t
}
";

/// The type of a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    /// `&S`.
    Whole,
    /// `&Vec<u64>`.
    List,
    /// `&I`.
    Inner,
    /// `&u64`.
    Num,
    /// `&[u64]`.
    Slice,
    /// `fn()`.
    Run,
    /// `fn() -> &u64`.
    Get,
}

use Ty::{Get, Inner, List, Num, Run, Slice, Whole};

/// The reference types.
const REFS: [Ty; 5] = [Whole, List, Inner, Num, Slice];

const fn text(t: Ty) -> &'static str {
    match t {
        Whole => "&S",
        List => "&Vec<u64>",
        Inner => "&I",
        Num => "&u64",
        Slice => "&[u64]",
        Run => "fn()",
        Get => "fn() -> &u64",
    }
}

type Env = Vec<(String, Ty)>;

fn of(env: &Env, t: Ty) -> Vec<String> {
    let named = env.iter().filter(|(_, x)| *x == t);
    named.map(|(n, _)| n.clone()).collect()
}

struct Gen {
    rng: Rng,
    names: usize,
}

impl Gen {
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    fn one(&mut self, all: &[String]) -> String {
        self.rng.pick(all)
    }

    /// An expression of type `t`.
    fn expr(&mut self, env: &Env, t: Ty, depth: usize) -> String {
        if let Some(d) = depth.checked_sub(1) {
            let y = self.rng.below(100);
            match y {
                0..=7 => return format!("id({})", self.expr(env, t, d)),
                8..=13 => {
                    let a = self.expr(env, t, d);
                    return format!("first({a}, {})", self.expr(env, t, d));
                }
                14..=19 => {
                    let a = self.expr(env, t, d);
                    return format!("if k {{ {a} }} else {{ {} }}", self.expr(env, t, d));
                }
                20..=24 => return format!("({}, 1).0", self.expr(env, t, d)),
                25..=29 if REFS.contains(&t) => {
                    return format!("call0(|| {})", self.expr(env, t, d));
                }
                30..=33 if REFS.contains(&t) => {
                    return format!("{{\nlet u = {}\nu }}", self.expr(env, t, d));
                }
                _ => {}
            }
        }
        let named = of(env, t);
        if !named.is_empty() && self.rng.chance(60) {
            return self.one(&named);
        }
        let s = self.one(&of(env, Whole));
        let gets = of(env, Get);
        match t {
            Whole => s,
            List => format!("&{s}.v"),
            Slice => format!("&{s}.v[]"),
            Inner => self.one(&[format!("&{s}.i"), format!("inn({s})"), format!("&{s}.e[0]")]),
            Num if !gets.is_empty() && self.rng.chance(40) => format!("{}()", self.one(&gets)),
            Num => self.one(&[
                format!("&{s}.n"),
                format!("at({s})"),
                format!("&{s}.v[0]"),
                format!("&{s}.i.m"),
            ]),
            Run => self.closure(env, 1),
            Get => format!("|| {}", self.expr(env, Num, 0)),
        }
    }

    /// A change through the reference `x` of type `t`.
    fn change(&mut self, x: &str, t: Ty) -> String {
        let all: &[&str] = match t {
            Whole => &[
                "$.n += 1",
                "$.v.push(1)",
                "$.v[0] += 1",
                "$.i.m += 1",
                "$.i = I { m: 77 }",
                "$.o = Some(5)",
                "$.e[0].m += 1",
                "$.v = [5]",
                "$.v.clear()",
                "wn($)",
                "wv(&$.v)",
                "wi(&$.i)",
                "for w in $.v[] { w += 1 }",
                "for w in $.e[] { w.m += 1 }",
                "match $.o {\nSome(w) => { w += 1 },\nNone => {},\n}",
            ],
            List => &["$.push(2)", "$[0] += 1", "wv($)"],
            Inner => &["$.m += 1", "wi($)"],
            Num => &["$ += 1", "wq($)"],
            Slice => &["$[0] += 1", "wl($)", "for w in $ { w += 1 }"],
            Run | Get => &["print(0)"],
        };
        self.rng.pick(all).replace('$', x)
    }

    /// A read or a change of a place, or a run of a function value.
    fn access(&mut self, env: &Env) -> String {
        let runs = of(env, Run);
        if !runs.is_empty() && self.rng.chance(40) {
            return format!("{}()", self.one(&runs));
        }
        let all: Vec<(String, Ty)> = env
            .iter()
            .filter(|(_, t)| REFS.contains(t))
            .cloned()
            .collect();
        let (x, t) = self.rng.pick(&all);
        if self.rng.chance(40) {
            let read = match t {
                Whole => format!("{x}.n"),
                List => format!("{x}.len()"),
                Inner => format!("{x}.m"),
                Slice => format!("{x}[0]"),
                Num | Run | Get => x,
            };
            return format!("print({read})");
        }
        self.change(&x, t)
    }

    fn closure(&mut self, env: &Env, depth: usize) -> String {
        let runs = of(env, Run);
        let y = self.rng.below(100);
        if y < 25 && !runs.is_empty() {
            let f = self.one(&runs);
            return self.one(&[f.clone(), format!("|| {f}()"), format!("mk({f})")]);
        }
        if y < 33 {
            return format!("wr({})", self.expr(env, Whole, 1));
        }
        let mut e = env.clone();
        let mut lines = Vec::new();
        for _ in 0..self.rng.pick(&[1, 1, 2]) {
            lines.push(self.stmt(&mut e, depth.saturating_sub(1)));
        }
        format!("|| {{\n{}\n() }}", lines.join("\n"))
    }

    /// A statement. It adds the name that it binds to `env`.
    fn stmt(&mut self, env: &mut Env, depth: usize) -> String {
        let x = self.rng.below(100);
        if depth == 0 || x < 22 {
            return self.access(env);
        }
        let d = depth - 1;
        match x {
            22..=46 => {
                let t = self
                    .rng
                    .pick(&[Whole, List, Inner, Num, Num, Slice, Run, Run, Get]);
                let e = self.expr(env, t, 2);
                let y = self.name("x");
                env.push((y.clone(), t));
                format!("let {y} = {e}")
            }
            47..=53 => {
                let refs: Vec<(String, Ty)> = env
                    .iter()
                    .filter(|(_, t)| REFS.contains(t))
                    .cloned()
                    .collect();
                let (y, t) = self.rng.pick(&refs);
                format!("{y} = {}", self.expr(env, t, 2))
            }
            54..=60 => {
                let a = self.closure(env, depth);
                let b = self.closure(env, 0);
                self.one(&[
                    format!("apply({a})"),
                    format!("bg({a})"),
                    format!("fork({a}, {b})"),
                ])
            }
            61..=65 => format!("if k {{\n{}\n() }}", self.stmt(&mut env.clone(), d)),
            66..=69 => format!(
                "for j in 0..2 {{\n{}\n() }}",
                self.stmt(&mut env.clone(), d)
            ),
            70..=75 => {
                let s = self.name("s");
                format!(
                    "scope {{ {s} =>\n{s}.spawn({})\n() }}",
                    self.closure(env, depth)
                )
            }
            76..=82 => {
                let e = self.expr(env, Num, 1);
                let q = self.name("q");
                let mut inner = env.clone();
                inner.push((q.clone(), Num));
                let s = self.stmt(&mut inner, d);
                format!(
                    "handle Gv {{ fn gv() {{ resume({e}) }} }} in {{\nlet {q} = gv()\n{s}\n() }}"
                )
            }
            83..=88 => {
                let a = self.access(env);
                format!("handle Op {{ fn op() {{\n{a}\nresume(()) }} }} in {{\nop()\n() }}")
            }
            89..=94 => {
                let h = self.name("h");
                format!(
                    "let {h} = K {{ g: {} }}\nlet g{h} = {h}.g\ng{h}()",
                    self.closure(env, depth)
                )
            }
            _ => {
                let h = self.name("l");
                let a = self.closure(env, depth);
                format!(
                    "let {h} = [{a}, {}]\nlet g{h} = {h}[0]\ng{h}()",
                    self.closure(env, 0)
                )
            }
        }
    }
}

/// The program of a seed.
fn program(seed: u64) -> String {
    let mut g = Gen {
        rng: Rng(seed),
        names: 0,
    };
    let mut sig = vec![(Whole, true)];
    for _ in 0..g.rng.pick(&[0, 0, 1, 1, 2]) {
        let t = g.rng.pick(&[Whole, List, Inner, Num, Slice, Run]);
        sig.push((t, t != Run && g.rng.chance(50)));
    }
    let mut env: Env = Vec::new();
    let mut params = vec!["k: bool".to_string()];
    let mut args = vec!["true".to_string()];
    for &(t, shared) in &sig {
        let n = g.name("p");
        let mode = if shared { " @ shared" } else { "" };
        params.push(format!("{n}: {}{mode}", text(t)));
        let x = if shared { "a" } else { "b" };
        args.push(match t {
            Whole => format!("&{x}"),
            List => format!("&{x}.v"),
            Inner => format!("&{x}.i"),
            Num => format!("&{x}.n"),
            Slice => format!("&{x}.v[]"),
            Run | Get => format!("|| {x}.n += 1"),
        });
        env.push((n, t));
    }
    let mut lines = Vec::new();
    for _ in 0..g.rng.pick(&[1, 2, 2, 3]) {
        lines.push(g.stmt(&mut env, 2));
    }
    // The result can be a closure that `main` runs.
    let (ret, last, call) = if g.rng.chance(25) {
        (" -> fn()", g.closure(&env, 1), "let r = target($)\nr()")
    } else {
        ("", "()".to_string(), "target($)")
    };
    let value = "S { n: 1, v: [1, 2], i: I { m: 3 }, o: Some(4), e: [I { m: 5 }] }";
    format!(
        "{HEAD}fn target({}){ret} {{\n{}\n{last}\n}}\nfn main() / async, par {{\nlet a = \
         {value}\nlet b = {value}\nlet d = dig(&a)\n{}\nlet z = [0]\nif d != dig(&a) {{ \
         print(z[9]) }}\n}}\n",
        params.join(", "),
        lines.join("\n"),
        call.replace('$', &args.join(", "))
    )
}

/// The value of the environment variable `name`, or `default`.
fn env_or(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |v| v.parse().expect("a number"))
}

#[test]
fn an_accepted_program_does_not_change_shared_data() {
    let dir = dir("shared_refs");
    let from = env_or("SHARED_REFS_FROM", 0);
    let seeds: Vec<u64> = (from..from + env_or("SHARED_REFS_COUNT", 4000)).collect();
    let results = in_parallel(&seeds, |&seed| {
        let path = dir.join(format!("s{seed}.wf"));
        std::fs::write(&path, program(seed)).unwrap();
        let (pkg, checked) = check(&path);
        let fault = run_error(&pkg, &checked).map(|e| e.to_string());
        (checked.ok(), check_text(&pkg, &checked), fault)
    });
    let (mut bad, mut holes) = (Vec::new(), Vec::new());
    let (mut accepted, mut faults) = (0, 0);
    for (seed, (ok, text, fault)) in seeds.iter().zip(&results) {
        accepted += usize::from(*ok);
        faults += usize::from(fault.is_some());
        if ["error[W00", "error[W01", "error[W08"]
            .iter()
            .any(|c| text.contains(c))
        {
            bad.push(format!("s{seed}: {text}"));
        }
        if let (true, Some(e)) = (ok, fault) {
            holes.push(format!("s{seed}: {e}"));
        }
    }
    eprintln!(
        "SHARED_REFS: {} programs, {faults} with a fault, {accepted} accepted",
        seeds.len()
    );
    assert!(
        bad.is_empty(),
        "{} programs do not type-check:\n{}",
        bad.len(),
        bad.iter().take(5).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        holes.is_empty(),
        "the data of a `@ shared` argument changed, the checker accepts ({}):\n{}",
        holes.len(),
        holes.join("\n")
    );
}
