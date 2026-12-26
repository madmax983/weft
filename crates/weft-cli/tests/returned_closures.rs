//! A differential test of the checker for closures with parameters that
//! functions give back.
//!
//! A random program has generic functions that make closures (`bind`,
//! `konst`, `comp`, `eta`, `flip`) and random functions, closures and clauses
//! that give closures back. Each closure gets, keeps, changes or gives back
//! places of two lists. A read of a freed cell that the oracle finds must be
//! an error of the checker.
//!
//! `RETURNED_CLOSURES_FROM` and `RETURNED_CLOSURES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the generic functions of each program.
const HEAD: &str = r"struct P { n: u64 }
effect Ga { fn ga() -> &P }
effect Gf { fn gf(q: &P) -> fn() -> &P }
effect Gu { fn gu(q: &P) -> &P }
fn p(n: u64) -> P { P { n: n } }
fn id<T>(x: T) -> T { x }
fn call<A, B>(f: fn(A) -> B, a: A) -> B { f(a) }
fn call0<B>(f: fn() -> B) -> B { f() }
fn bind<A, B>(f: fn(A) -> B, a: A) -> fn() -> B { || f(a) }
fn konst<A, B>(b: B) -> fn(A) -> B { |a| b }
fn comp<A, B, C>(f: fn(A) -> B, g: fn(B) -> C) -> fn(A) -> C { |a| g(f(a)) }
fn eta<A, B>(f: fn(A) -> B) -> fn(A) -> B { |a| f(a) }
fn flip<A, B, C>(f: fn(A) -> fn(B) -> C, b: B) -> fn(A) -> C {
    |a| {
        let g = f(a)
        g(b)
    }
}
fn snd<A, B>(a: A, b: B) -> B { b }
fn keep<B>(f: fn(), b: B) -> fn() -> B {
    || {
        f()
        b
    }
}
fn after(f: fn(&Vec<P>), b: &P) -> fn(&Vec<P>) {
    |a| {
        f(a)
        print(b.n)
    }
}
";

/// A type of a value of a program.
#[derive(Clone, Debug, PartialEq)]
enum Ty {
    /// `&P`.
    Ref,
    /// `&Vec<P>`.
    List,
    /// A function type: the parameters and the result.
    Fun(Vec<Self>, Option<Box<Self>>),
}

impl Ty {
    fn fun(params: Vec<Self>, ret: Option<Self>) -> Self {
        Self::Fun(params, ret.map(Box::new))
    }

    fn text(&self) -> String {
        match self {
            Self::Ref => "&P".to_string(),
            Self::List => "&Vec<P>".to_string(),
            Self::Fun(ps, r) => {
                let ps: Vec<String> = ps.iter().map(Self::text).collect();
                let r = r
                    .as_ref()
                    .map_or(String::new(), |r| format!(" -> {}", r.text()));
                format!("fn({}){r}", ps.join(", "))
            }
        }
    }
}

/// The function types of the values.
fn fun_types() -> Vec<Ty> {
    let (r, v) = (Ty::Ref, Ty::List);
    let unit = Ty::fun(vec![], None);
    let get = Ty::fun(vec![], Some(r.clone()));
    let map = Ty::fun(vec![r.clone()], Some(r.clone()));
    vec![
        unit.clone(),
        get.clone(),
        map.clone(),
        Ty::fun(vec![r.clone()], Some(get.clone())),
        Ty::fun(vec![get.clone()], Some(r.clone())),
        Ty::fun(vec![get.clone()], Some(get.clone())),
        Ty::fun(vec![r.clone()], None),
        Ty::fun(vec![v.clone()], None),
        Ty::fun(vec![v.clone()], Some(r.clone())),
        Ty::fun(vec![v], Some(get.clone())),
        Ty::fun(vec![r.clone()], Some(map)),
        Ty::fun(vec![], Some(get)),
        Ty::fun(vec![r.clone()], Some(unit.clone())),
        Ty::fun(vec![unit.clone()], Some(unit)),
        Ty::fun(vec![r.clone(), r.clone()], Some(r)),
    ]
}

/// The names in scope, with their types.
type Env = Vec<(String, Ty)>;

/// The names of `env` with type `t`.
fn of(env: &Env, t: &Ty) -> Vec<String> {
    let named = env.iter().filter(|(_, x)| x == t);
    named.map(|(n, _)| n.clone()).collect()
}

/// `env` with one more name.
fn with(env: &Env, name: &str, t: Ty) -> Env {
    let mut e = env.clone();
    e.push((name.to_string(), t));
    e
}

/// The writer of one program.
struct Gen {
    rng: Rng,
    names: usize,
    /// The functions of the program: the parameters and the result.
    fns: Vec<(String, Vec<Ty>, Ty)>,
}

impl Gen {
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    fn exprs(&mut self, env: &Env, ts: &[Ty], depth: usize) -> String {
        let all: Vec<String> = ts.iter().map(|t| self.expr(env, t, depth)).collect();
        all.join(", ")
    }

    /// A call that gives a value of type `t`.
    fn app(&mut self, env: &Env, t: &Ty, depth: usize) -> Option<String> {
        let mut all: Vec<(String, Vec<Ty>)> = Vec::new();
        for (n, x) in env {
            if let Ty::Fun(ps, Some(r)) = x {
                if **r == *t {
                    all.push((n.clone(), ps.clone()));
                }
            }
        }
        for (f, ps, r) in &self.fns {
            if r == t {
                all.push((f.clone(), ps.clone()));
                all.push((f.clone(), ps.clone()));
            }
        }
        if all.is_empty() {
            return None;
        }
        let (f, ps) = self.rng.pick(&all);
        Some(format!("{f}({})", self.exprs(env, &ps, depth)))
    }

    /// A closure from a generic function that makes closures.
    fn made(&mut self, env: &Env, ps: &[Ty], r: Option<&Ty>, d: usize) -> Option<String> {
        let get = Ty::fun(vec![], Some(Ty::Ref));
        let b = self.rng.pick(&[Ty::Ref, get]);
        let ret = r.cloned();
        if ps.is_empty() {
            if let (Some(r), true) = (&ret, self.rng.chance(35)) {
                let f = self.expr(env, &Ty::fun(vec![], None), d);
                return Some(format!("keep({f}, {})", self.expr(env, r, d)));
            }
            let f = self.closure(env, std::slice::from_ref(&b), r, d);
            return Some(format!("bind({f}, {})", self.expr(env, &b, d)));
        }
        if ps.len() != 1 {
            return None;
        }
        if ps == [Ty::List] && ret.is_none() {
            let f = self.closure(env, ps, None, d);
            return Some(format!("after({f}, {})", self.expr(env, &Ty::Ref, d)));
        }
        let z = self.rng.below(100);
        if z < 35 {
            let t = Ty::fun(ps.to_vec(), ret);
            return Some(format!("eta({})", self.expr(env, &t, d)));
        }
        let r = ret?;
        if z < 55 {
            return Some(format!("konst({})", self.expr(env, &r, d)));
        }
        if z < 80 {
            let f = self.closure(env, ps, Some(&b), d);
            let g = self.closure(env, &[b], Some(&r), d);
            return Some(format!("comp({f}, {g})"));
        }
        let inner = Ty::fun(vec![Ty::Ref], Some(r));
        let f = self.closure(env, ps, Some(&inner), d);
        Some(format!("flip({f}, {})", self.expr(env, &Ty::Ref, d)))
    }

    /// An expression of type `t`.
    fn expr(&mut self, env: &Env, t: &Ty, depth: usize) -> String {
        let named = of(env, t);
        if *t == Ty::List {
            return self.rng.pick(&named);
        }
        if let Some(d) = depth.checked_sub(1) {
            if let Some(e) = self.big_expr(env, t, d) {
                return e;
            }
        }
        if *t == Ty::Ref {
            if !named.is_empty() && self.rng.chance(60) {
                return self.rng.pick(&named);
            }
            let v = self.rng.pick(&of(env, &Ty::List));
            return format!("&{v}[{}]", self.rng.pick(&[0, 0, 1]));
        }
        if !named.is_empty() && self.rng.chance(55) {
            return self.rng.pick(&named);
        }
        let Ty::Fun(ps, r) = t else {
            unreachable!("the other types return above")
        };
        self.closure(env, ps, r.as_deref(), depth)
    }

    /// An expression of type `t` with parts of depth `d`.
    fn big_expr(&mut self, env: &Env, t: &Ty, d: usize) -> Option<String> {
        let y = self.rng.below(100);
        let get = Ty::fun(vec![], Some(Ty::Ref));
        Some(match y {
            0..=29 => return self.app(env, t, d),
            30..=33 => format!("id({})", self.expr(env, t, d)),
            34..=37 => {
                let a = self.expr(env, t, d);
                format!("if k {{ {a} }} else {{ {} }}", self.expr(env, t, d))
            }
            38..=40 => format!("call0(|| {})", self.expr(env, t, d)),
            41..=43 => {
                let q = self.name("q");
                let body = self.expr(&with(env, &q, Ty::Ref), t, d);
                format!("call(|{q}: &P| {body}, {})", self.expr(env, &Ty::Ref, d))
            }
            44..=45 => {
                let other = self.rng.pick(&[Ty::Ref, Ty::fun(vec![], None), get]);
                let a = self.expr(env, &other, d);
                format!("snd({a}, {})", self.expr(env, t, d))
            }
            46..=48 => format!("({}, 1).0", self.expr(env, t, d)),
            49..=52 => {
                let m = self.name("m");
                let map = Ty::fun(vec![Ty::Ref], Some(Ty::Ref));
                let of = self.rng.pick(&[Ty::Ref, get, map]);
                let a = self.expr(env, &of, d);
                let b = self.expr(&with(env, &m, of), t, d);
                format!("{{\nlet {m} = {a}\n{b} }}")
            }
            53..=67 => match t {
                Ty::Fun(ps, r) => return self.made(env, ps, r.as_deref(), d),
                _ => return None,
            },
            _ => return None,
        })
    }

    /// A closure with parameters of the types `ps`.
    fn closure(&mut self, env: &Env, ps: &[Ty], r: Option<&Ty>, depth: usize) -> String {
        let named = of(env, &Ty::fun(ps.to_vec(), r.cloned()));
        if !named.is_empty() && self.rng.chance(20) {
            return self.rng.pick(&named);
        }
        let names: Vec<String> = ps.iter().map(|_| self.name("a")).collect();
        let mut e = env.clone();
        e.extend(names.iter().cloned().zip(ps.iter().cloned()));
        let d = depth.saturating_sub(1);
        let body = match r {
            None => format!("{}\n()", self.stmt(&mut e, depth.min(1))),
            Some(r) if self.rng.chance(70) => self.expr(&e, r, d),
            Some(r) => {
                let s = self.stmt(&mut e, d.min(1));
                format!("{s}\n{}", self.expr(&e, r, d))
            }
        };
        let list: Vec<String> = names
            .iter()
            .zip(ps)
            .map(|(n, t)| format!("{n}: {}", t.text()))
            .collect();
        format!("|{}| {{\n{body} }}", list.join(", "))
    }

    /// A change of a list.
    fn write(&mut self, env: &Env) -> String {
        let v = self.rng.pick(&of(env, &Ty::List));
        let (push, pop) = (format!("{v}.push(p(7))"), format!("{v}.pop()\n()"));
        let (clear, set) = (format!("{v}.clear()"), format!("{v}[0] = p(8)"));
        self.rng.pick(&[push.clone(), push, clear, set, pop])
    }

    /// A statement. It adds the name that it binds to `env`.
    fn stmt(&mut self, env: &mut Env, depth: usize) -> String {
        let x = self.rng.below(1000);
        let refs = of(env, &Ty::Ref);
        if x < 220 {
            return self.write(env);
        }
        if x < 420 && !refs.is_empty() {
            return format!("print({}.n)", self.rng.pick(&refs));
        }
        let d = depth.saturating_sub(1);
        if x < 500 {
            let runs: Vec<(String, Vec<Ty>, bool)> = env
                .iter()
                .filter_map(|(n, t)| match t {
                    Ty::Fun(ps, r) if r.as_deref() != Some(&Ty::Ref) => {
                        Some((n.clone(), ps.clone(), r.is_some()))
                    }
                    _ => None,
                })
                .collect();
            if !runs.is_empty() {
                let (f, ps, value) = self.rng.pick(&runs);
                let end = if value { "\n()" } else { "" };
                return format!("{f}({}){end}", self.exprs(env, &ps, d));
            }
        }
        if depth == 0 {
            let r = self.name("r");
            let e = self.expr(env, &Ty::Ref, 1);
            env.push((r.clone(), Ty::Ref));
            return format!("let {r} = {e}");
        }
        if x < 860 {
            let mut kinds = vec![Ty::Ref; 6];
            kinds.extend(fun_types());
            let t = self.rng.pick(&kinds);
            let y = self.name(if t == Ty::Ref { "r" } else { "f" });
            let e = self.expr(env, &t, 2);
            env.push((y.clone(), t));
            return format!("let {y} = {e}");
        }
        if x < 890 {
            return format!("if k {{\n{}\n() }}", self.stmt(&mut env.clone(), d));
        }
        if x < 920 {
            return format!(
                "for i in 0..2 {{\n{}\n() }}",
                self.stmt(&mut env.clone(), d)
            );
        }
        self.handled(env, x, d)
    }

    /// A `handle` whose clause gives a reference or a closure.
    fn handled(&mut self, env: &Env, x: usize, d: usize) -> String {
        let (r, q) = (self.name("r"), self.name("q"));
        let inner = with(env, &q, Ty::Ref);
        let mut body = with(env, &r, Ty::Ref);
        let (clause, start) = if x < 945 {
            let e = self.expr(env, &Ty::Ref, 1);
            (
                format!("Ga {{ fn ga() {{ resume({e}) }} }}"),
                format!("let {r} = ga()"),
            )
        } else if x < 980 {
            let get = Ty::fun(vec![], Some(Ty::Ref));
            let e = self.expr(&inner, &get, 1);
            let f = self.name("f");
            let a = self.expr(env, &Ty::Ref, 1);
            body.push((f.clone(), get));
            (
                format!("Gf {{ fn gf({q}) {{ resume({e}) }} }}"),
                format!("let {f} = gf({a})\nlet {r} = {f}()"),
            )
        } else {
            let e = self.expr(&inner, &Ty::Ref, 1);
            let a = self.expr(env, &Ty::Ref, 1);
            (
                format!("Gu {{ fn gu({q}) {{ resume({e}) }} }}"),
                format!("let {r} = gu({a})"),
            )
        };
        let s = self.stmt(&mut body, d);
        format!("handle {clause} in {{\n{start}\n{s}\nprint({r}.n) }}")
    }

    /// A function that gives back a closure.
    fn function(&mut self) -> String {
        let mut kinds = fun_types();
        kinds.extend([Ty::Ref, Ty::List]);
        let mut sig = vec![Ty::List];
        for _ in 0..self.rng.pick(&[0, 1, 1, 2]) {
            sig.push(self.rng.pick(&kinds));
        }
        let ret = self.rng.pick(&fun_types());
        let mut env: Env = Vec::new();
        for t in &sig {
            let n = self.name("p");
            env.push((n, t.clone()));
        }
        let params: Vec<String> = env
            .iter()
            .map(|(n, t)| format!("{n}: {}", t.text()))
            .collect();
        let mut lines: Vec<String> = Vec::new();
        for _ in 0..self.rng.pick(&[0, 0, 1, 1, 2]) {
            lines.push(self.stmt(&mut env, 1));
        }
        lines.push(self.expr(&env, &ret, 2));
        let body = lines.join("\n").replace("if k", "if true");
        let f = self.name("fn");
        let head = format!("fn {f}({}) -> {}", params.join(", "), ret.text());
        self.fns.push((f, sig, ret));
        format!("{head} {{\n{body}\n}}\n")
    }
}

/// The program of a seed and its kind.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        rng: Rng(seed),
        names: 0,
        fns: Vec::new(),
    };
    let mut src = HEAD.to_string();
    let fns = g.rng.pick(&[1, 2, 2, 3]);
    for _ in 0..fns {
        src.push_str(&g.function());
    }
    let mut env = vec![("v".to_string(), Ty::List), ("w".to_string(), Ty::List)];
    let mut lines = Vec::new();
    for _ in 0..g.rng.pick(&[2, 3, 4, 5]) {
        lines.push(g.stmt(&mut env, 2));
    }
    if let Some(r) = of(&env, &Ty::Ref).last() {
        if g.rng.chance(50) {
            lines.push(g.write(&env));
        }
        lines.push(format!("print({r}.n)"));
    }
    let case = format!(
        "fn case(v: &Vec<P>, w: &Vec<P>, k: bool) {{\n{}\n()\n}}\nfn main() {{\n",
        lines.join("\n")
    );
    src.push_str(&case);
    for (i, k) in [true, false].into_iter().enumerate() {
        let call = format!(
            "let v{i} = [p(1), p(2), p(3)]\nlet w{i} = [p(4), p(5), p(6)]\ncase(&v{i}, &w{i}, {k})\n"
        );
        src.push_str(&call);
    }
    src.push_str("}\n");
    (src, format!("{fns} functions"))
}

#[test]
fn a_fault_of_a_returned_closure_is_an_error() {
    let results = outcomes("RETURNED_CLOSURES", 4000, program);
    assert_faults("RETURNED_CLOSURES", &results);
}
