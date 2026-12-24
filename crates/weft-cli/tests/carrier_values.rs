//! A generated differential test of the checker for values that go through
//! generic code, containers, function values, handlers and tasks.
//!
//! Each case is a program from a random generator with a fixed seed. A
//! payload (a reference, a closure or a linear value) goes through a chain of
//! steps. A step does one of these things:
//!
//! - it wraps the value: a generic struct, an `Option`, a tuple, a `Vec`, an
//!   `Rc` object or a closure that gives the value back;
//! - it unwraps the value: a field, a `match`, an index, `pop`, a call;
//! - it moves the value with no change of its type: a generic function, a
//!   recursive one, a callback, an argument or the value of a `resume`, the
//!   value of a clause, a handler that forwards, the result of a task or of a
//!   scope, a field write, a closure that gives it back.
//!
//! A step binds its value with a `let`, or it assigns a local in a frame: a
//! branch, a loop, a clause before or after its `resume`, a handled body, a
//! task, a `fork` branch, a timeout body or a closure. At one point of the
//! chain, a statement changes or moves the owner of the data that the payload
//! points into (a local, a field, an `Rc` object or a parameter). At the end
//! the program unwraps the value and uses it.
//!
//! `clause_values.rs` and `ref_values.rs` list the places and the frames of
//! one step. This test makes chains of steps, thus it finds a fact that one
//! step loses and a later step needs.
//!
//! `main` runs `case(c, d)` for each value of the branch conditions, with
//! `--unchecked --oracle`. Each program where the oracle finds a fault must
//! have a checker error (soundness). Each program that the checker accepts
//! and whose run has no fault also runs with `--fact-oracle`. The test prints
//! the count of programs that the checker rejects and that run with no fault,
//! with a histogram. Many of them are correct rejections of a race or of a
//! path that the run does not take: that count need not be 0.
//!
//! A second test counts the bodies in the soundness gap of track P
//! (`GAP_BODIES`), as `ref_values.rs` does.
//!
//! `CARRIER_VALUES_FROM` and `CARRIER_VALUES_COUNT` select other seeds (a
//! search for new holes). `CARRIER_VALUES_FP=1` prints each false positive
//! and `CARRIER_VALUES_GAP=1` prints each body of the gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::{check, check_text, gap_of, run_error};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 12_000;

const HEAD: &str = "struct G<T> { x: T }
struct Cell2 { items: Vec<u64>, n: u64 }
struct Own { a: Vec<u64>, b: Vec<u64> }
linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn show(x: &u64) { print(x) }
fn give(v: Vec<u64>) { }
fn apply(f: fn()) { f() }
fn twice(f: fn()) { f(); f() }
fn id<T>(x: T) -> T { x }
fn mk_g<T>(x: T) -> G<T> { G { x: x } }
fn un_g<T>(g: G<T>) -> T { g.x }
fn mk_o<T>(x: T) -> Option<T> { Some(x) }
fn or<T>(o: Option<T>, d: T) -> T { match o { Some(q) => q, None => d } }
fn mk_t<T>(x: T) -> (T, u64) { (x, 1) }
fn un_t<T>(p: (T, u64)) -> T { p.0 }
fn mk_v<T>(x: T) -> Vec<T> { [x] }
fn put<T>(v: &Vec<T>, x: T) / mut(v) { v.push(x) }
fn set<T>(g: &G<T>, x: T) / mut(g) { g.x = x }
fn call0<T>(f: fn() -> T) -> T { f() }
fn ap1<T>(f: fn(T) -> T, x: T) -> T { f(x) }
fn first<T, U>(a: T, b: U) -> T { a }
fn swap2<T>(p: (T, T)) -> (T, T) { let (a, b) = p; (b, a) }
fn rec<T>(x: T, n: u64) -> T { if n > 0 { rec(x, n - 1) } else { x } }
effect N { fn n() }
fn n2() / N { n() }
";

/// A frame around a statement `{}`.
const FRAMES: [&str; 16] = [
    "if c { {} }",
    "if d { {} } else { print(1) }",
    "while true { {}; break }",
    "apply(|| { {} })",
    "handle N { fn n() { {}; resume(()) } } in { n() }",
    "handle N { fn n() { resume(()); {} } } in { n2() }",
    "handle N { fn n() { resume(()) } } in { n(); {} }",
    "scope { s => s.spawn(|| { {} }); () }",
    "scope { s => let h = s.spawn(|| { {} }); h.join() }",
    "{ {} }",
    "twice(|| { {} })",
    "fork(|| { {} }, || print(0))",
    "for i in 0..2 { {} }",
    "handle N { fn n() { print(2) } } in { {}; n() }",
    "with_timeout(5.s) { {} }",
    "handle Fail { fn fail(m) { print(m) } } in { {}; fail(\"x\") }",
];

/// The data that goes through the chain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Payload {
    /// A reference into the owner.
    Ref,
    /// A closure that reads or changes the owner.
    Closure,
    /// A linear value.
    Linear,
}

/// A carrier around a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Wrap {
    Struct,
    Option,
    Tuple,
    Vec,
    Rc,
    Thunk,
}

/// The carriers of a value, the outer one last.
type Shape = Vec<Wrap>;

/// The generator `splitmix64`: the same programs on each machine.
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number below `n`.
    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n).unwrap()).unwrap()
    }

    /// True in `percent` of 100 calls.
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    /// One of the values of `all`.
    fn pick<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())].clone()
    }
}

/// The value of a step.
enum Value {
    /// An expression: the caller binds it.
    Expr(String),
    /// A local that already holds it.
    Local(String),
}

/// A program while the generator writes it.
struct Gen {
    rng: Rng,
    payload: Payload,
    names: usize,
    effects: Vec<String>,
    lines: Vec<String>,
}

impl Gen {
    /// A new name that begins with `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    fn line(&mut self, l: impl Into<String>) {
        self.lines.push(l.into());
    }

    /// The type of a value with the carriers `t`.
    fn ty(&self, t: &[Wrap]) -> String {
        let Some((w, rest)) = t.split_last() else {
            return match self.payload {
                Payload::Ref => "&u64",
                Payload::Closure => "fn()",
                Payload::Linear => "Tx",
            }
            .to_string();
        };
        let u = self.ty(rest);
        match w {
            Wrap::Struct => format!("G<{u}>"),
            Wrap::Option => format!("Option<{u}>"),
            Wrap::Tuple => format!("({u}, u64)"),
            Wrap::Vec => format!("Vec<{u}>"),
            Wrap::Rc => format!("Rc<G<{u}>>"),
            Wrap::Thunk => format!("fn() -> {u}"),
        }
    }

    /// Another value of that type, with no data of the owner.
    fn other(&self, t: &[Wrap]) -> String {
        let Some((w, rest)) = t.split_last() else {
            return match self.payload {
                Payload::Ref => "&k",
                Payload::Closure => "|| print(0)",
                Payload::Linear => "begin(9)",
            }
            .to_string();
        };
        let u = self.other(rest);
        match w {
            Wrap::Struct => format!("G {{ x: {u} }}"),
            Wrap::Option => format!("Some({u})"),
            Wrap::Tuple => format!("({u}, 2)"),
            Wrap::Vec => format!("[{u}]"),
            Wrap::Rc => format!("Rc.new(G {{ x: {u} }})"),
            Wrap::Thunk => format!("|| ({u})"),
        }
    }

    /// Puts the value `x` into a carrier.
    fn wrap(&mut self, x: &str, t: &mut Shape) -> Value {
        use Wrap::{Option, Rc, Struct, Thunk, Tuple, Vec};
        let w = self.rng.pick(&[
            Struct, Struct, Option, Option, Tuple, Tuple, Vec, Vec, Rc, Thunk,
        ]);
        t.push(w);
        let forms = match w {
            Struct => vec![format!("G {{ x: {x} }}"), format!("mk_g({x})")],
            Option => vec![format!("Some({x})"), format!("mk_o({x})")],
            Tuple => vec![format!("({x}, 1)"), format!("mk_t({x})")],
            Vec => vec![format!("[{x}]"), format!("mk_v({x})"), String::new()],
            Rc => vec![
                format!("Rc.new(G {{ x: {x} }})"),
                format!("Rc.new(mk_g({x}))"),
            ],
            Thunk => vec![format!("|| {x}")],
        };
        let e = self.rng.pick(&forms);
        if !e.is_empty() {
            return Value::Expr(e);
        }
        let y = self.name("x");
        let ty = self.ty(t);
        self.line(format!("let {y}: {ty} = Vec.new()"));
        let l = self
            .rng
            .pick(&[format!("{y}.push({x})"), format!("put(&{y}, {x})")]);
        self.line(l);
        Value::Local(y)
    }

    /// Takes the value out of its outer carrier.
    fn unwrap(&mut self, x: &str, t: &mut Shape) -> Value {
        let w = t.pop().unwrap();
        let d = self.other(t);
        let forms = match w {
            Wrap::Struct => vec![format!("{x}.x"), format!("un_g({x})")],
            Wrap::Option => vec![
                format!("match {x} {{ Some(q) => q, None => {d} }}"),
                format!("or({x}, {d})"),
            ],
            Wrap::Tuple => vec![format!("{x}.0"), format!("un_t({x})")],
            Wrap::Vec => vec![
                format!("{x}[0]"),
                format!("or({x}.pop(), {d})"),
                format!("match {x}.pop() {{ Some(q) => q, None => {d} }}"),
            ],
            Wrap::Rc => vec![format!("{x}.x"), format!("{x}.clone().x")],
            Wrap::Thunk => vec![format!("{x}()"), format!("call0({x})")],
        };
        Value::Expr(self.rng.pick(&forms))
    }

    /// Moves the value with no change of its type.
    fn carry(&mut self, x: &str, t: &[Wrap]) -> Value {
        let ty = self.ty(t);
        let d = self.other(t);
        let e = match self.rng.below(21) {
            0 => format!("id({x})"),
            1 => format!("rec({x}, 1)"),
            2 => format!("ap1(|q: {ty}| q, {x})"),
            3 => {
                let f = self.name("f");
                self.line(format!("let {f} = |q: {ty}| id(q)"));
                format!("{f}({x})")
            }
            4 => {
                let (a, y) = (self.name("a"), self.name("x"));
                self.line(format!("let ({a}, {y}) = swap2(({x}, {d}))"));
                return Value::Local(y);
            }
            5 => format!("first({x}, 1)"),
            6 => format!("{{ let z = {x}; z }}"),
            7 => x.to_string(),
            8 => format!("if c {{ {x} }} else {{ {d} }}"),
            9 => format!("match c {{ true => {x}, false => {d} }}"),
            10 => {
                let g = self.name("g");
                self.line(format!("let {g} = G {{ x: {d} }}"));
                let l = self
                    .rng
                    .pick(&[format!("set(&{g}, {x})"), format!("{g}.x = {x}")]);
                self.line(l);
                self.rng.pick(&[format!("{g}.x"), format!("un_g({g})")])
            }
            11 => {
                let f = self.name("f");
                self.line(format!("let {f} = || {x}"));
                format!("{f}()")
            }
            12 => {
                let y = self.name("x");
                self.line(format!("let {y}: {ty} = {d}"));
                self.line(format!("{y} = {x}"));
                return Value::Local(y);
            }
            13 => {
                let b = self.rng.pick(&["n()", "n2()", "print(1)"]);
                format!("handle N {{ fn n() {{ resume(()) }} }} in {{ {b}; {x} }}")
            }
            14 => format!("scope {{ s => let h = s.spawn(|| {x}); h.join() }}"),
            15 => {
                let f = self.name("f");
                self.line(format!("let {f} = || {x}"));
                format!("scope {{ s => let h = s.spawn({f}); h.join() }}")
            }
            16 => format!("scope {{ s => {x} }}"),
            _ => return self.through_an_effect(x, &ty, &d),
        };
        Value::Expr(e)
    }

    /// Moves the value through an operation of an effect of its own.
    fn through_an_effect(&mut self, x: &str, ty: &str, d: &str) -> Value {
        let (e, o) = (self.name("E"), self.name("op"));
        let sig = |s: String| format!("effect {e} {{ fn {o}{s} }}");
        match self.rng.below(4) {
            // The value of a `resume`.
            0 => {
                self.effects.push(sig(format!("() -> {ty}")));
                let b = self.rng.pick(&[format!("{o}()"), format!("id({o}())")]);
                Value::Expr(format!(
                    "handle {e} {{ fn {o}() {{ resume({x}) }} }} in {{ {b} }}"
                ))
            }
            // The argument of an operation.
            1 => {
                self.effects.push(sig(format!("(a: {ty})")));
                let y = self.name("x");
                self.line(format!("let {y}: {ty} = {d}"));
                self.line(format!(
                    "handle {e} {{ fn {o}(a) {{ {y} = a; resume(()) }} }} in {{ {o}({x}) }}"
                ));
                Value::Local(y)
            }
            // A handler that forwards to an outer handler.
            2 => {
                self.effects.push(sig(format!("(a: {ty}) -> {ty}")));
                let outer = self.rng.pick(&["a", "id(a)"]);
                let inner = self.rng.pick(&[
                    format!("resume({o}(a))"),
                    format!("let q = {o}(a); resume(q)"),
                ]);
                Value::Expr(format!(
                    "handle {e} {{ fn {o}(a) {{ resume({outer}) }} }} in {{ \
                     handle {e} {{ fn {o}(a) {{ {inner} }} }} in {{ {o}({x}) }} }}"
                ))
            }
            // The value of a clause that does not resume.
            _ => {
                self.effects.push(sig("()".to_string()));
                Value::Expr(format!(
                    "handle {e} {{ fn {o}() {{ {x} }} }} in {{ {o}(); {d} }}"
                ))
            }
        }
    }

    /// Puts the statement `s` into a frame.
    fn frame(&mut self, s: &str) -> String {
        self.rng.pick(&FRAMES).replace("{}", s)
    }

    /// Gives the value a name: a `let`, or an assignment in a frame.
    fn bind(&mut self, v: Value, t: &[Wrap]) -> String {
        let e = match v {
            Value::Local(y) => return y,
            Value::Expr(e) => e,
        };
        let y = self.name("x");
        if self.rng.chance(70) {
            self.line(format!("let {y} = {e}"));
        } else {
            let (ty, d) = (self.ty(t), self.other(t));
            self.line(format!("let {y}: {ty} = {d}"));
            let l = self.frame(&format!("{y} = {e}"));
            self.line(l);
        }
        y
    }
}

/// The owners of the data: name, setup and the place of the vector.
const OWNERS: [(&str, &str, &str); 4] = [
    ("vec", "let v = [1, 2]", "v"),
    ("field", "let v = Own { a: [1, 2], b: [3] }", "v.a"),
    (
        "rc",
        "let v = Rc.new(Cell2 { items: [1, 2], n: 1 })",
        "v.items",
    ),
    ("param", "print(0)", "v"),
];

/// The program of the seed `seed`, with its payload.
fn program(seed: u64) -> (String, Payload) {
    let mut rng = Rng(seed);
    let payload = rng.pick(&[
        Payload::Ref,
        Payload::Ref,
        Payload::Closure,
        Payload::Closure,
        Payload::Linear,
    ]);
    let (owner, setup, p) = rng.pick(&OWNERS);
    let mut g = Gen {
        rng,
        payload,
        names: 0,
        effects: Vec::new(),
        lines: vec!["let k = 4".to_string(), setup.to_string()],
    };
    // A closure that changes the owner: a reference must not live over it.
    let mut changes = false;
    let start = match payload {
        Payload::Ref => format!("&{p}[0]"),
        Payload::Linear => "begin(1)".to_string(),
        Payload::Closure => match g.rng.below(3) {
            0 => format!("|| print({p}[0])"),
            1 => {
                g.line(format!("let r0 = &{p}[0]"));
                "|| print(r0)".to_string()
            }
            _ => {
                changes = true;
                g.line(format!("let r0 = &{p}[0]"));
                format!("|| {p}.push(9)")
            }
        },
    };
    let mut t = Shape::new();
    let mut x = g.bind(Value::Expr(start), &t);
    let mut before = vec![(x.clone(), t.clone())];
    let steps = 2 + g.rng.below(5);
    let action = g.rng.below(steps + 1);
    for i in 0..=steps {
        if i == action && !changes && payload != Payload::Linear {
            let mut all = vec![
                format!("{p}.push(9)"),
                format!("{p}.push(9)"),
                format!("{p}.clear()"),
                format!("let q9 = {p}.pop()"),
            ];
            if matches!(owner, "vec" | "field") {
                all.extend([format!("give({p})"), format!("{p} = [5, 6]")]);
            }
            let mut a = g.rng.pick(&all);
            if g.rng.chance(60) {
                a = g.frame(&a);
            }
            g.line(a);
        }
        if i == steps {
            break;
        }
        let c = g.rng.below(100);
        let v = if c < 35 && t.len() < 3 {
            g.wrap(&x, &mut t)
        } else if c < 60 && !t.is_empty() {
            g.unwrap(&x, &mut t)
        } else {
            g.carry(&x, &t)
        };
        x = g.bind(v, &t);
        before.push((x.clone(), t.clone()));
    }
    // An earlier value can also be the one that the program uses.
    if g.rng.chance(15) {
        (x, t) = g.rng.pick(&before);
    }
    while !t.is_empty() {
        let v = g.unwrap(&x, &mut t);
        x = g.bind(v, &t);
    }
    let uses = match payload {
        Payload::Ref => vec![format!("print({x})"), format!("show({x})")],
        Payload::Closure => vec![
            format!("{x}()"),
            format!("apply({x})"),
            format!("twice({x})"),
        ],
        Payload::Linear => vec![
            format!("rollback({x})"),
            format!("rollback({x})"),
            format!("rollback({x}); print(1)"),
            "print(3)".to_string(),
        ],
    };
    let mut u = g.rng.pick(&uses);
    if g.rng.chance(30) {
        u = g.frame(&u);
    }
    g.line(u);
    if changes {
        g.line("print(r0)");
    }
    let body = g.lines.join("\n    ");
    let cases = if owner == "param" {
        format!(
            "fn inner(v: &Vec<u64>, c: bool, d: bool) {{\n    {body}\n}}\n\
             fn case(c: bool, d: bool) {{ let v0 = [1, 2]; inner(&v0, c, d); print(v0.len()) }}"
        )
    } else {
        format!("fn case(c: bool, d: bool) {{\n    {body}\n}}")
    };
    let src = format!(
        "{HEAD}{}\n{cases}\nfn main() {{ handle Fail {{ fn fail(m) {{ print(m) }} }} in {{ \
         case(true, true); case(true, false); case(false, true); case(false, false) }} }}\n",
        g.effects.join("\n")
    );
    (src, payload)
}

/// One program of the test.
struct Case {
    seed: u64,
    payload: Payload,
    src: String,
}

/// The result of one case.
struct Outcome {
    /// The checker rejects the program.
    rejected: bool,
    /// The error of the run, if the oracle finds a fault.
    fault: Option<String>,
    /// The text of the diagnostics.
    text: String,
    /// The bodies in the soundness gap.
    gap: Vec<String>,
    /// The error of the fact oracle on an accepted program with no fault.
    facts: Option<String>,
}

/// Checks a case, runs it and gets its proof coverage, with one check.
fn outcome(c: &Case, d: &Path) -> Outcome {
    let p = d.join(format!("g{}.wf", c.seed));
    std::fs::write(&p, &c.src).unwrap();
    let (pkg, checked) = check(&p);
    let fault = run_error(&pkg, &checked)
        .map(|e| e.to_string())
        // A read of an element of an empty vector stops the run: the
        // program has no memory fault.
        .filter(|e| !e.contains("out of bounds"));
    let facts = (fault.is_none() && checked.ok())
        .then(|| differential::run_with(&pkg, &checked, true))
        .flatten()
        .map(|e| e.to_string())
        .filter(|e| !e.contains("out of bounds"));
    Outcome {
        rejected: !checked.ok(),
        fault,
        text: check_text(&pkg, &checked),
        gap: gap_of(&checked),
        facts,
    }
}

/// The value of the environment variable `name`, or `default`.
fn env_or(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |v| v.parse().expect("a number"))
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| {
        let from = env_or("CARRIER_VALUES_FROM", 0);
        let all: Vec<Case> = (from..from + env_or("CARRIER_VALUES_COUNT", COUNT))
            .map(|seed| {
                let (src, payload) = program(seed);
                Case { seed, payload, src }
            })
            .collect();
        let d = differential::dir("carrier_values");
        let done = differential::in_parallel(&all, |c| outcome(c, &d));
        all.into_iter().zip(done).collect()
    })
}

/// The codes of the errors of a check, in order and with no repeats.
fn codes(text: &str) -> String {
    let codes: std::collections::BTreeSet<&str> = text
        .lines()
        .filter_map(|l| l.strip_prefix("error[")?.split(']').next())
        .collect();
    codes.into_iter().collect::<Vec<_>>().join(",")
}

/// Prints the counts of a histogram, the largest first.
fn print_hist(title: &str, hist: BTreeMap<String, usize>) {
    let mut top: Vec<_> = hist.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    eprintln!("{title}:");
    for (k, n) in top.iter().take(25) {
        eprintln!("  {n:5} {k}");
    }
}

/// The messages of the cases for which `f` gives one.
fn failures(all: &[(Case, Outcome)], f: impl Fn(&Outcome) -> Option<&String>) -> Vec<String> {
    all.iter()
        .filter_map(|(c, o)| f(o).map(|e| format!("g{} ({:?}): {e}", c.seed, c.payload)))
        .collect()
}

#[test]
fn each_fault_of_a_carried_value_is_an_error() {
    let results = outcomes();
    let bad = failures(results, |o| {
        ["error[W00", "error[W01", "error[W08"]
            .iter()
            .any(|c| o.text.contains(c))
            .then_some(&o.text)
    });
    let holes = failures(results, |o| o.fault.as_ref().filter(|_| !o.rejected));
    let facts = failures(results, |o| o.facts.as_ref());
    let mut fps: BTreeMap<String, usize> = BTreeMap::new();
    for (c, o) in results
        .iter()
        .filter(|(_, o)| o.rejected && o.fault.is_none())
    {
        let k = codes(&o.text);
        if std::env::var_os("CARRIER_VALUES_FP").is_some() {
            eprintln!("fp: g{}: {k}", c.seed);
        }
        *fps.entry(format!("{:?} {k}", c.payload)).or_default() += 1;
    }
    eprintln!(
        "carrier values: {} programs, {} with a fault, {} accepted, {} rejected with no fault",
        results.len(),
        results.iter().filter(|(_, o)| o.fault.is_some()).count(),
        results.iter().filter(|(_, o)| !o.rejected).count(),
        fps.values().sum::<usize>()
    );
    print_hist("rejected with no fault, by payload and error", fps);
    assert!(
        bad.is_empty(),
        "{} programs do not type-check:\n{}",
        bad.len(),
        bad.iter().take(5).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        holes.is_empty(),
        "the oracle faults, the checker accepts ({}):\n{}",
        holes.len(),
        holes.join("\n")
    );
    assert!(
        facts.is_empty(),
        "the fact oracle fails on accepted programs ({}):\n{}",
        facts.len(),
        facts.join("\n")
    );
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
const GAP_BODIES: usize = 855;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_carried_values_does_not_grow() {
    let results = outcomes();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut gap = 0;
    for (c, o) in results {
        for b in &o.gap {
            gap += 1;
            let why = b.split_once("] ").map_or(b.as_str(), |(_, w)| w);
            *reasons.entry(why.to_string()).or_default() += 1;
            if std::env::var_os("CARRIER_VALUES_GAP").is_some() {
                eprintln!("gap: g{}: {b}", c.seed);
            }
        }
    }
    eprintln!(
        "carrier values: {} programs, soundness gap: {gap} bodies",
        results.len()
    );
    print_hist("the gap by reason", reasons);
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the carried values changes: {gap}, at most {GAP_BODIES}"
    );
}
