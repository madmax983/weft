//! A differential test of the checker for references into `Rc` objects that
//! a function or a clause keeps while other code runs.
//!
//! A callback or a clause can have a handle of the same object. It can change
//! the object, or give the handle a new value, while a function around the
//! run holds a reference into the object. A read of a freed cell that the
//! oracle finds must be an error of the checker.
//!
//! `KEPT_RC_REFS_FROM` and `KEPT_RC_REFS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};
use std::fmt::Write as _;

/// The types, the effects and the fixed functions of each program.
const HEAD: &str = r"struct S { v: Vec<u64> }
struct T { s: Rc<S>, w: Vec<u64>, o: Option<Rc<S>> }
effect E { fn poke()
fn look(x: &u64) }
effect U { fn up() }
fn new(n: u64) -> Rc<S> { Rc.new(S { v: [n] }) }
fn make(s: Rc<S>) -> Rc<T> { Rc.new(T { s: s, w: [2], o: Some(new(8)) }) }
fn see(x: &u64) -> &u64 in x.. / E { poke()
x }
fn both(f: fn(), x: &u64) { f()
print(x) }
fn give(g: fn(&u64), x: &u64) { g(x) }
";

/// The names in scope.
#[derive(Clone)]
struct Scope {
    /// The local handles of an `S`.
    objects: Vec<String>,
    /// The first name of `objects` can get a new value.
    owned: bool,
    /// The references.
    refs: Vec<String>,
    /// The closures with no parameter.
    plain: Vec<String>,
    /// The closures with a reference parameter.
    taking: Vec<String>,
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of functions before this one.
    calls: usize,
    /// The number of names made.
    made: usize,
    /// The kinds of changes that the program has.
    kinds: &'a [usize],
    /// True if a call can get each reference, not only `q`.
    mixed: bool,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// A place that holds an `Rc<S>`.
    fn handle(&mut self, sc: &Scope) -> String {
        match self.rng.below(5) {
            0 | 1 => "t.s".to_string(),
            2 => "b".to_string(),
            _ => self.rng.pick(&sc.objects),
        }
    }

    /// A new value of an `Rc<S>`.
    fn object(&mut self, sc: &Scope) -> String {
        if self.rng.chance(30) {
            "new(4)".to_string()
        } else {
            format!("{}.clone()", self.handle(sc))
        }
    }

    /// A list in an object.
    fn list(&mut self, sc: &Scope) -> String {
        if self.rng.chance(35) {
            "t.w".to_string()
        } else {
            format!("{}.v", self.handle(sc))
        }
    }

    /// A reference.
    fn value(&mut self, sc: &Scope) -> String {
        match self.rng.below(8) {
            0..=4 => format!("&{}[0]", self.list(sc)),
            5 => format!("see(&{}[0])", self.list(sc)),
            _ => self.rng.pick(&sc.refs),
        }
    }

    /// A change of an object or of a handle.
    fn change(&mut self, sc: &Scope) -> String {
        let kind = self.kinds[self.rng.below(self.kinds.len())];
        match kind {
            0 => format!("{}.push(3)", self.list(sc)),
            1 => format!("{} = [1]", self.list(sc)),
            2 => format!("t.s = {}", self.object(sc)),
            3 if sc.owned => format!("{} = {}", sc.objects[0], self.object(sc)),
            4 => "poke()".to_string(),
            5 => "up()".to_string(),
            6 => format!("t.o = Some({})", self.object(sc)),
            _ => format!("print({})", self.rng.pick(&sc.refs)),
        }
    }

    /// `count` statements in a new scope.
    fn block(&mut self, depth: usize, sc: &Scope, count: usize) -> String {
        let mut sc = sc.clone();
        let lines: Vec<String> = (0..count).map(|_| self.stmt(depth, &mut sc)).collect();
        lines.join("\n")
    }

    /// A function value with no parameter.
    fn plain(&mut self, depth: usize, sc: &Scope) -> String {
        if !sc.plain.is_empty() && self.rng.chance(50) {
            return self.rng.pick(&sc.plain);
        }
        let body = if self.rng.chance(60) {
            self.change(sc)
        } else {
            self.block(depth + 1, sc, 2)
        };
        format!("|| {{\n{body}\n}}")
    }

    /// A function value with a reference parameter.
    fn taking(&mut self, depth: usize, sc: &Scope) -> String {
        if !sc.taking.is_empty() && self.rng.chance(50) {
            return self.rng.pick(&sc.taking);
        }
        let p = self.name("p");
        let mut inner = sc.clone();
        inner.refs.push(p.clone());
        let count = 1 + self.rng.below(3);
        let body = self.block(depth + 1, &inner, count);
        format!("|{p}: &u64| {{\n{body}\n}}")
    }

    /// A statement. A new name goes into `sc`.
    fn stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        match self.rng.below(22) {
            0 => {
                let (k, e) = (self.name("k"), self.object(sc));
                sc.objects.push(k.clone());
                format!("let {k} = {e}")
            }
            1..=3 => {
                let (r, e) = (self.name("r"), self.value(sc));
                sc.refs.push(r.clone());
                format!("let {r} = {e}")
            }
            4..=6 => self.change(sc),
            7 if depth < 3 => {
                let (f, e) = (self.name("f"), self.plain(depth, sc));
                sc.plain.push(f.clone());
                format!("let {f} = {e}")
            }
            8 if !sc.plain.is_empty() => format!("{}()", self.rng.pick(&sc.plain)),
            9 if !sc.taking.is_empty() => {
                format!("{}({})", self.rng.pick(&sc.taking), self.value(sc))
            }
            10 | 11 if depth < 3 => {
                format!("both({}, {})", self.plain(depth, sc), self.value(sc))
            }
            12 if depth < 3 => format!("give({}, {})", self.taking(depth, sc), self.value(sc)),
            13 | 14 if self.calls > 0 && depth < 3 => {
                let (i, k) = (self.rng.below(self.calls), self.handle(sc));
                let q = if self.mixed {
                    self.value(sc)
                } else {
                    "q".to_string()
                };
                let (f, g) = (self.plain(depth, sc), self.taking(depth, sc));
                format!("t{i}({k}.clone(), t.clone(), {q}, {f}, {g})")
            }
            15 => format!("look({})", self.value(sc)),
            16 if depth < 2 => {
                let i = self.name("i");
                format!("for {i} in 0..2 {{\n{}\n}}", self.block(depth + 1, sc, 2))
            }
            17 if depth < 2 => {
                let k = self.name("o");
                let mut inner = sc.clone();
                inner.objects = vec![k.clone()];
                inner.owned = false;
                let body = self.block(depth + 1, &inner, 2);
                format!("match t.o {{ Some({k}) => {{\n{body}\n}}, None => () }}")
            }
            18 if depth < 2 => {
                let (up, body) = (self.block(depth + 1, sc, 1), self.block(depth + 1, sc, 2));
                format!("handle U {{ fn up() {{ {up}\nresume(()) }} }} in {{\n{body}\n}}")
            }
            19 if depth < 2 => {
                let mut inner = sc.clone();
                inner.refs.push("x".to_string());
                let (poke, look) = (
                    self.block(depth + 1, sc, 1),
                    self.block(depth + 1, &inner, 2),
                );
                let body = self.block(depth + 1, sc, 2);
                format!("handle E {{ fn poke() {{ {poke}\nresume(()) }}\nfn look(x) {{ {look}\nresume(()) }} }} in {{\n{body}\n}}")
            }
            _ => format!("print({})", self.rng.pick(&sc.refs)),
        }
    }
}

/// The code of the clauses. The first one of each list is the plain one.
const POKES: &[&str] = &[
    "()",
    "b.v.push(1)",
    "t.w.push(1)",
    "t.s = new(3)",
    "k = new(4)",
    "t.s.v.push(3)",
    "up()",
];
const LOOKS: &[&str] = &[
    "print(x)",
    "up()\nprint(x)",
    "b.v.push(1)\nprint(x)",
    "t.s = new(3)\nprint(x)",
    "o = x",
    "t.w.push(1)",
];

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let calm = 10 * rng.below(10);
    let count = rng.below(3);
    let mixed = rng.chance(40);
    let kinds: Vec<usize> = (0..=rng.below(3)).map(|_| rng.below(8)).collect();
    let mut src = HEAD.to_string();
    let scope = |object: &str, plain: &[&str], taking: &[&str]| Scope {
        objects: vec![object.to_string()],
        owned: true,
        refs: vec!["q".to_string()],
        plain: plain.iter().map(ToString::to_string).collect(),
        taking: taking.iter().map(ToString::to_string).collect(),
    };
    for i in 0..count {
        let lines = 1 + rng.below(3);
        let mut writer = Writer {
            rng: &mut rng,
            calls: i,
            made: 0,
            kinds: &kinds,
            mixed,
        };
        let body = writer.block(0, &scope("c", &["f"], &["g"]), lines);
        writeln!(
            src,
            "fn t{i}(b: Rc<S>, t: Rc<T>, q: &u64, f: fn(), g: fn(&u64)) / mut(S.v), mut(T.w), mut(T.s), mut(T.o), E, U {{\nlet c = b.clone()\n{body}\n}}"
        )
        .unwrap();
    }
    let lines = 1 + rng.below(4);
    let mut writer = Writer {
        rng: &mut rng,
        calls: count,
        made: 0,
        kinds: &kinds,
        mixed,
    };
    let body = writer.block(0, &scope("k", &[], &[]), lines);
    let [up, poke, look] = [&POKES[..6], POKES, LOOKS].map(|all| {
        if rng.chance(calm) {
            all[0]
        } else {
            rng.pick(all)
        }
    });
    writeln!(
        src,
        "fn main() {{\nlet z = [5]\nlet b = new(1)\nlet t = make(new(2))\nlet k = new(3)\nlet o = &z[0]\nlet q = &z[0]\nhandle U {{ fn up() {{ {up}\nresume(()) }} }} in {{\nhandle E {{ fn poke() {{ {poke}\nresume(()) }}\nfn look(x) {{ {look}\nresume(()) }} }} in {{\n{body}\n}}\n}}\n}}"
    )
    .unwrap();
    (src, format!("{count} functions"))
}

#[test]
fn a_change_of_an_object_with_a_kept_reference_is_an_error() {
    let results = outcomes("KEPT_RC_REFS", 8000, program);
    assert_faults("KEPT_RC_REFS", &results);
}
