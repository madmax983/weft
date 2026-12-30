//! A differential test of the checker for functions that give references to the
//! callbacks of their caller, and get references from them (hole hunt round 28).
//!
//! Each program has a function `mid` with a random body. It gives `keep` and
//! `give` a reference into the list `v`, a local or a parameter, in closures,
//! tasks, clauses and blocks. The callbacks of `main` can keep these references,
//! read them later, and change a list. If the checker accepts the program, no run
//! of it has a fault.
//!
//! `CALLBACK_REFS_FROM` and `CALLBACK_REFS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the callees of each program.
const HEAD: &str = "effect Q { fn q(x: &u64) }
struct S { f: fn(&u64) }
fn call(a: fn()) { a() }
fn ap(a: fn(&u64), x: &u64) { a(x) }
fn ap2(a: fn(&u64), x: &u64, b: fn()) { a(x); b(); a(x) }
fn via(a: fn(&u64) -> Option<&u64>, x: &u64) -> Option<&u64> { a(x) }
fn keep(a: fn(&u64)) -> fn(&u64) { a }
fn wrap(a: fn(&u64)) -> fn(&u64) { |x| a(x) }
fn bg(a: fn()) / async { scope { s => s.spawn(a); () } }
";

/// The callback `f`. `SEE` reads the kept reference.
const TAKES: [&str; 6] = [
    "|x| { SEE; k = Some(x) }",
    "|x| { k = Some(x) }",
    "|x| print(x)",
    "|x| { SEE }",
    "|x| { print(x); k = Some(&w[0]) }",
    "|x| { SEE; k = Some(&w[0]) }",
];

/// The callback `g`, which gives a reference back.
const GIVES: [&str; 6] = [
    "|x| Some(x)",
    "|x| Some(&w[0])",
    "|x| { k = Some(x); k }",
    "|x| k",
    "|x| { let o = k; k = Some(x); o }",
    "|x| { w.push(3); Some(x) }",
];

/// The callback `h`.
const RUNS: [&str; 7] = [
    "|| w.push(2)",
    "|| { SEE }",
    "|| z.push(2)",
    "|| print(3)",
    "|| { k = Some(&w[0]) }",
    "|| { SEE; w.push(2) }",
    "|| { k = None }",
];

/// The code that reads the kept reference.
const SEE: &str = "match k { Some(y) => print(y), None => print(0) }";

/// The names in scope.
#[derive(Clone)]
struct Scope {
    /// The functions that take a reference.
    fns: Vec<String>,
    /// The references.
    refs: Vec<String>,
}

impl Scope {
    /// The scope with the reference `r`, which is then a frequent choice.
    fn with(&self, r: &str) -> Self {
        let mut s = self.clone();
        s.refs.extend([r.to_string(), r.to_string()]);
        s
    }
}

/// The state of a random body.
struct Body<'a> {
    /// The random numbers.
    rng: &'a mut Rng,
    /// The number of names.
    names: u32,
    /// `mid` changes the list `v`.
    pushes: bool,
    /// The body can perform `q`.
    performs: bool,
}

impl Body<'_> {
    /// A new name that starts with `p`.
    fn name(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }

    /// A reference.
    fn reference(&mut self, sc: &Scope) -> String {
        if self.rng.chance(40) {
            return "&v[0]".to_string();
        }
        self.rng.pick(&sc.refs)
    }

    /// One to four statements and `()`.
    fn block(&mut self, depth: u32, sc: &Scope) -> String {
        let mut sc = sc.clone();
        let mut out = String::new();
        for _ in 0..=self.rng.below(4) {
            out.push_str(&self.statement(depth, &mut sc));
            out.push_str("; ");
        }
        out + "()"
    }

    /// A statement with no block.
    fn simple(&mut self, sc: &mut Scope) -> String {
        match self.rng.below(10) {
            0..=2 => format!("{}({})", self.rng.pick(&sc.fns), self.reference(sc)),
            3 if self.pushes => "v.push(4)".to_string(),
            4 if self.performs => format!("q({})", self.reference(sc)),
            5 => format!("print({})", self.reference(sc)),
            6 | 7 => {
                let x = self.name("x");
                let s = format!("let {x} = {}", self.reference(sc));
                sc.refs.push(x);
                s
            }
            _ => "h()".to_string(),
        }
    }

    /// One statement. It can add a name to `sc`.
    fn statement(&mut self, depth: u32, sc: &mut Scope) -> String {
        if depth == 0 || self.rng.chance(50) {
            return self.simple(sc);
        }
        let d = depth - 1;
        match self.rng.below(15) {
            0 => {
                let (f, w) = (self.name("f"), self.rng.pick(&["keep", "wrap"]));
                let s = format!("let {f} = {w}({})", self.rng.pick(&sc.fns));
                sc.fns.push(f);
                s
            }
            1 => {
                let (f, y) = (self.name("f"), self.name("y"));
                let s = format!("let {f} = |{y}| {{ {} }}", self.block(d, &sc.with(&y)));
                sc.fns.push(f);
                s
            }
            2 => format!("call(|| {{ {} }})", self.block(d, sc)),
            3 => format!("ap({}, {})", self.rng.pick(&sc.fns), self.reference(sc)),
            4 => format!("ap2({}, {}, h)", self.rng.pick(&sc.fns), self.reference(sc)),
            5 => {
                let s = self.name("s");
                let (t, b) = (self.block(d, sc), self.block(d, sc));
                format!("scope {{ {s} => {s}.spawn(|| {{ {t} }}); {b} }}")
            }
            6 => {
                let s = self.name("s");
                let (t, b) = (self.block(d, sc), self.block(d, sc));
                format!("scope {{ {s} => {s}.spawn(|| {{ {t} }}).join(); {b} }}")
            }
            7 => format!("for i in 0..2 {{ {} }}", self.block(d, sc)),
            8 => format!("bg(|| {{ {} }})", self.block(d, sc)),
            9 => {
                let l = self.name("l");
                let inner = sc.with(&format!("&{l}[0]"));
                format!("{{ let {l} = [7]; {} }}", self.block(d, &inner))
            }
            10 if self.performs => {
                let y = self.name("y");
                let (c, b) = (self.block(d, &sc.with(&y)), self.block(d, sc));
                format!("handle Q {{ fn q({y}) {{ {c}; resume(()) }} }} in {{ {b} }}")
            }
            11 => {
                let (b, f) = (self.name("b"), self.name("f"));
                let s = format!(
                    "let {b} = S {{ f: {} }}; let {f} = {b}.f",
                    self.rng.pick(&sc.fns)
                );
                sc.fns.push(f);
                s
            }
            12 => {
                let (c, b) = (self.block(d, sc), self.block(d, sc));
                format!("handle Fail {{ fn fail(m) {{ {c} }} }} in {{ {b}; fail(\"x\") }}")
            }
            _ => {
                let (o, y) = (self.name("o"), self.name("y"));
                let run = self.rng.pick(&["g(", "via(g, "]);
                let between = self.rng.pick(&["h(); ", "", ""]);
                let (x, b) = (self.reference(sc), self.block(d, &sc.with(&y)));
                format!(
                    "let {o} = {run}{x}); {between}match {o} {{ Some({y}) => {{ {b} }}, None => () }}"
                )
            }
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let depth = 1 + u32::try_from(rng.below(2)).unwrap();
    let (pushes, performs) = (rng.chance(30), rng.chance(30));
    let mut body = Body {
        rng: &mut rng,
        names: 0,
        pushes,
        performs,
    };
    let sc = Scope {
        fns: vec!["f".to_string()],
        refs: vec!["r".to_string()],
    };
    let code = body.block(depth, &sc);
    let params = "(f: fn(&u64), g: fn(&u64) -> Option<&u64>, h: fn(), r: &u64, v: &Vec<u64>)";
    let row = if pushes {
        "/ async, fail, mut(v)"
    } else {
        "/ async, fail"
    };
    let mid = if performs {
        let clause = rng.pick(&["print(x)", "f(x)", "h()"]);
        format!(
            "fn run{params} {row}, Q {{ {code} }}
fn mid{params} {row} {{ handle Q {{ fn q(x) {{ {clause}; resume(()) }} }} in {{ run(f, g, h, r, v) }} }}"
        )
    } else {
        format!("fn mid{params} {row} {{ {code} }}")
    };
    let (f, g, h) = (rng.pick(&TAKES), rng.pick(&GIVES), rng.pick(&RUNS));
    let (r, v) = (
        rng.pick(&["&t[0]", "&w[0]", "&z[0]"]),
        rng.pick(&["&z", "&z", "&w"]),
    );
    let last = rng.pick(&["SEE", "()", "()"]);
    let main = format!(
        "fn main() / async, fail {{ let w = [1]; let z = [5]; let t = [6]; let k: Option<&u64> = None
    mid({f}, {g}, {h}, {r}, {v}); {last} }}"
    )
    .replace("SEE", SEE);
    (format!("{HEAD}{mid}\n{main}\n"), format!("depth {depth}"))
}

#[test]
fn callbacks_with_references_have_no_accepted_fault() {
    let results = outcomes("CALLBACK_REFS", 1500, program);
    assert_faults("CALLBACK_REFS", &results);
    // The checker accepts a good part of the programs.
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(accepted * 5 > results.len(), "accepted: {accepted}");
}
