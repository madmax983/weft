//! A differential test of the checker for references into the payload of an
//! enum that a clause, a callback or a closure takes away.
//!
//! A `match` of an enum can move the payload, and a new variant frees it. A
//! function around the run, the clause itself or a closure can have a
//! reference into the payload, or to the whole enum. A read of a freed or
//! moved value that the oracle finds must be an error of the checker.
//!
//! `ENUM_PAYLOAD_REFS_FROM` and `ENUM_PAYLOAD_REFS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effects and the fixed functions of each program.
const HEAD: &str = r"enum N { One(Vec<u64>), Pair(u64, Vec<u64>), Sub(M), No }
enum M { In(Vec<u64>), Nil }
struct K { e: N, o: Option<Vec<u64>> }
struct Q { k: K, w: Vec<u64> }
effect P { fn poke() }
effect E { fn look(x: &u64) }
effect F { fn view(x: &N) }
fn mk(k: u64) -> N { if k == 0 { One([1]) } else { if k == 1 { Pair(2, [3]) } else { Sub(In([4])) } } }
fn sink(e: N) { }
fn first(e: &N) -> Option<&u64> { match e { One(v) => Some(&v[0]), Pair(n, v) => Some(&v[0]), Sub(m) => inner(m), No => None } }
fn inner(m: &M) -> Option<&u64> { match m { In(v) => Some(&v[0]), Nil => None } }
fn opt(o: &Option<Vec<u64>>) -> Option<&u64> { match o { Some(v) => Some(&v[0]), None => None } }
fn see(e: &N) { match first(e) { Some(x) => print(x), None => () } }
fn both(f: fn(), x: &u64) { f()
print(x) }
fn both_enum(f: fn(), e: &N) { f()
see(e) }
fn hold(e: &N) / P { match first(e) { Some(x) => { poke()
print(x) }, None => () } }
fn hold_enum(e: &N) / P { poke()
see(e) }
fn hold_part(e: &N) / P { match e { One(v) => { poke()
print(v[0]) }, Sub(m) => { poke()
match inner(m) { Some(x) => print(x), None => () } }, _ => poke() } }
fn pass(e: &N) -> Option<&u64> / P { let r = first(e)
poke()
r }
fn give(g: fn(&u64), x: &u64) { g(x) }
fn give_enum(g: fn(&N), e: &N) { g(e) }
fn wrap(x: &u64) / E { look(x)
print(x) }
";

/// The names in scope.
#[derive(Clone)]
struct Scope {
    /// The places that hold an `N`. The first one is the most frequent.
    enums: Vec<&'static str>,
    /// The references.
    refs: Vec<String>,
    /// The effects that a clause handles.
    effects: Vec<char>,
}

impl Scope {
    /// The scope with the reference `name` added. New names are more frequent.
    fn with(&self, name: &str) -> Self {
        let mut inner = self.clone();
        inner.refs.extend([name.to_string(), name.to_string()]);
        inner
    }
}

/// The places that hold an `Option<Vec<u64>>`.
const OPTIONS: &[&str] = &["o", "q.k.o", "b.o"];

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// The chance that a moved enum gets a new value.
    fill: usize,
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// A place that holds an enum.
    fn place(&mut self, sc: &Scope) -> &'static str {
        if self.rng.chance(40) {
            sc.enums[0]
        } else {
            self.rng.pick(&sc.enums)
        }
    }

    /// A move of a payload, or a new variant.
    fn take(&mut self, sc: &Scope) -> String {
        if self.rng.chance(12) {
            let (o, v) = (self.rng.pick(OPTIONS), self.name("v"));
            return match self.rng.below(3) {
                0 => format!("{o} = None"),
                1 => format!("{o} = Some([9])"),
                _ => format!("match {o} {{ Some({v}) => print({v}[0]), None => () }}"),
            };
        }
        let (e, v, w) = (self.place(sc), self.name("v"), self.name("w"));
        let new = format!("{e} = mk({})", self.rng.below(3));
        // The value of an `Rc` object cannot move out as a whole.
        let text = match self.rng.below(if e == "b.e" { 6 } else { 8 }) {
            0 => format!("{e} = No"),
            1 => new.clone(),
            2 => format!("match {e} {{ One({v}) => {{}}, _ => () }}"),
            3 => format!("match {e} {{ Pair(_, {v}) => {{ let {w} = {v}\nprint({w}[0]) }}, _ => () }}"),
            4 => format!("match {e} {{ Sub({v}) => {{ match {v} {{ In({w}) => {{}}, Nil => () }} }}, _ => () }}"),
            5 => format!("match {e} {{ One({v}) => {v}.push(7), _ => () }}"),
            6 => format!("sink({e})"),
            _ => format!("let {v} = {e}"),
        };
        if self.rng.chance(self.fill) {
            format!("{text}\n{new}")
        } else {
            text
        }
    }

    /// Statements that have a new reference into a payload.
    fn bind(&mut self, depth: usize, sc: &Scope) -> String {
        let (x, e) = (self.name("x"), self.place(sc));
        let old = self.rng.pick(&sc.refs);
        let kind = self.rng.below(5);
        let part = format!("&{x}[0]");
        let inner = sc.with(if kind == 1 { &part } else { &x });
        let body = self.block(depth + 1, &inner, 3);
        match kind {
            0 => {
                let o = self.rng.pick(OPTIONS);
                format!("match opt(&{o}) {{ Some({x}) => {{\n{body}\n}}, None => () }}")
            }
            1 => format!("match {e} {{ One({x}) => {{\n{body}\n}}, _ => () }}"),
            2 => format!("let {x} = {old}\nmatch first(&{e}) {{ Some(y{x}) => {{ {x} = y{x} }}, None => () }}\n{body}"),
            _ => format!("match first(&{e}) {{ Some({x}) => {{\n{body}\n}}, None => () }}"),
        }
    }

    /// A call with a function value.
    fn call(&mut self, depth: usize, sc: &Scope) -> String {
        let (r, e) = (self.rng.pick(&sc.refs), self.place(sc));
        match self.rng.below(5) {
            0 => format!("both(|| {{\n{}\n}}, {r})", self.block(depth + 1, sc, 2)),
            1 => format!(
                "both_enum(|| {{\n{}\n}}, &{e})",
                self.block(depth + 1, sc, 2)
            ),
            2 => {
                let p = self.name("p");
                let body = self.block(depth + 1, &sc.with(&p), 3);
                format!("give(|{p}: &u64| {{\n{body}\n}}, {r})")
            }
            3 => {
                let p = self.name("p");
                let body = self.block(depth + 1, sc, 2);
                format!("give_enum(|{p}: &N| {{\n{body}\nsee({p})\n}}, &{e})")
            }
            _ => {
                let f = self.name("f");
                let body = self.block(depth + 1, sc, 2);
                let next = self.stmt(depth + 1, sc);
                format!("let {f} = || {{\n{body}\n}}\n{next}\n{f}()")
            }
        }
    }

    /// A handler with a handled body.
    fn handle(&mut self, depth: usize, sc: &Scope) -> String {
        let effect = self.rng.pick(&['P', 'E', 'F']);
        let inner = if effect == 'E' {
            sc.with("x")
        } else {
            sc.clone()
        };
        let mut clause = String::new();
        if self.rng.chance(85) {
            clause = self.block(depth + 2, &inner, 2);
            clause.push('\n');
        }
        let late = if self.rng.chance(30) {
            format!("\nprint({})", self.rng.pick(&inner.refs))
        } else {
            String::new()
        };
        let head = match effect {
            'P' => format!("fn poke() {{ {clause}resume(()){late} }}"),
            'E' => format!("fn look(x) {{ {clause}resume(()){late} }}"),
            _ if self.rng.chance(50) => {
                format!("fn view(e) {{ {clause}see(e)\nresume(()){late} }}")
            }
            _ => format!("fn view(e) {{ {clause}resume(()){late}\nsee(e) }}"),
        };
        let mut handled = sc.clone();
        handled.effects.push(effect);
        let body = self.block(depth + 1, &handled, 3);
        format!("handle {effect} {{ {head} }} in {{\n{body}\n}}")
    }

    /// One to `most` statements.
    fn block(&mut self, depth: usize, sc: &Scope, most: usize) -> String {
        let count = 1 + self.rng.below(most);
        let lines: Vec<String> = (0..count).map(|_| self.stmt(depth, sc)).collect();
        lines.join("\n")
    }

    /// A statement.
    fn stmt(&mut self, depth: usize, sc: &Scope) -> String {
        let (kind, e, r) = (self.rng.below(100), self.place(sc), self.rng.pick(&sc.refs));
        match kind {
            0..=11 => self.take(sc),
            12..=25 if depth < 4 => self.bind(depth, sc),
            26..=39 if sc.effects.contains(&'P') => match self.rng.below(5) {
                0 => "poke()".to_string(),
                1 => format!("hold(&{e})"),
                2 => format!("hold_enum(&{e})"),
                3 => format!("hold_part(&{e})"),
                _ => format!("match pass(&{e}) {{ Some(z) => print(z), None => () }}"),
            },
            40..=53 if sc.effects.contains(&'E') => {
                let f = self.rng.pick(&["look", "wrap"]);
                format!("{f}({r})")
            }
            54..=63 if sc.effects.contains(&'F') => format!("view(&{e})"),
            64..=79 if depth < 4 => self.call(depth, sc),
            80..=89 if depth < 3 => self.handle(depth, sc),
            _ => format!("print({r})"),
        }
    }
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut enums = Vec::new();
    for _ in 0..=1 + rng.below(3) {
        enums.push(rng.pick(&["a", "l[0]", "q.k.e", "b.e"]));
    }
    let [a, l, q, b] = [(); 4].map(|()| rng.below(3));
    let mut writer = Writer {
        fill: 10 * rng.below(10),
        rng: &mut rng,
        made: 0,
    };
    let sc = Scope {
        enums,
        refs: vec!["&z[0]".to_string()],
        effects: Vec::new(),
    };
    let body = if writer.rng.chance(75) {
        writer.handle(0, &sc)
    } else {
        writer.block(0, &sc, 4)
    };
    let kind = format!("{} places", sc.enums.len());
    let src = format!(
        "{HEAD}fn main() {{\nlet z = [5]\nlet a = mk({a})\nlet l = [mk({l}), mk(0)]\nlet o = Some([6])\nlet q = Q {{ k: K {{ e: mk({q}), o: Some([7]) }}, w: [8] }}\nlet b = Rc.new(K {{ e: mk({b}), o: Some([9]) }})\n{body}\n}}\n"
    );
    (src, kind)
}

#[test]
fn a_moved_payload_with_a_live_reference_is_an_error() {
    let results = outcomes("ENUM_PAYLOAD_REFS", 8000, program);
    assert_faults("ENUM_PAYLOAD_REFS", &results);
}
