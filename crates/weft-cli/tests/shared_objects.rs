//! A differential test of the checker for two references into one value that
//! go to one function or one closure in two forms:
//!
//! - a reference into an `Rc` object and a handle of it (`f(&w.v, w)`);
//! - one parameter that holds two references (`f((&v, &v[0]))`).
//!
//! The function sees the two as separate values. It changes the value through
//! one of them while a reference through the other one is live, or while a
//! task has it. The functions of each program are random too. Such a program must have an error of the checker if the oracle finds
//! the fault.
//!
//! `SHARED_OBJECTS_FROM` and `SHARED_OBJECTS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effect and the fixed functions of each program.
const HEAD: &str = r"struct B { v: Vec<u64>, n: u64 }
struct K { h: Rc<B> }
enum E { Two(&Vec<u64>, &u64), Nil }
effect G { fn give(q: &Vec<u64>) }
fn run(f: fn() / async) / async { f() }
fn list(f: fn(&Vec<u64>) / async, x: &Vec<u64>) / async { f(x) }
fn call<A>(f: fn(A) / async, a: A) / async { f(a) }
fn then(f: fn() / async, x: &u64) / async { f()
print(x) }
fn renew(a: &Vec<u64>) / mut(a) { a.clear()
a.push(7) }
fn empty_and_read(a: &Vec<u64>, b: &u64) / mut(a) { a.clear()
print(b) }
fn first(a: &Vec<u64>) -> &u64 in a[] { &a[0] }
fn first_of(w: &Rc<B>) -> &u64 in B.v[] { &w.v[0] }
fn new(n: u64) -> Rc<B> { Rc.new(B { v: [n], n: n }) }
";

/// The deepest block that makes a new block.
const DEEP: usize = 3;

/// The kind of a parameter of a function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `&Vec<u64>`.
    List,
    /// `&u64`.
    Num,
    /// `Option<&Vec<u64>>`.
    MaybeList,
    /// `Rc<B>`.
    Handle,
    /// `&Rc<B>`.
    HandleRef,
    /// `K`.
    Holder,
    /// `Vec<Rc<B>>`.
    Handles,
    /// `fn(&Vec<u64>)`.
    ListFn,
    /// `(&Vec<u64>, &u64)`.
    Pair,
    /// `&(&Vec<u64>, &u64)`.
    PairRef,
    /// `Box<(&Vec<u64>, &u64)>`.
    BoxedPair,
    /// `&Rc<(&Vec<u64>, &u64)>`.
    CountedPair,
    /// `Option<(&Vec<u64>, &u64)>`.
    MaybePair,
    /// `E`, an enum with two references.
    Variant,
    /// `Vec<&Vec<u64>>`.
    Lists,
    /// `(Vec<&u64>, &Vec<u64>)`.
    Nums,
}

impl Kind {
    /// The type in the text of a program.
    const fn text(self) -> &'static str {
        match self {
            Self::List => "&Vec<u64>",
            Self::Num => "&u64",
            Self::MaybeList => "Option<&Vec<u64>>",
            Self::Handle => "Rc<B>",
            Self::HandleRef => "&Rc<B>",
            Self::Holder => "K",
            Self::Handles => "Vec<Rc<B>>",
            Self::ListFn => "fn(&Vec<u64>) / async",
            Self::Pair => "(&Vec<u64>, &u64)",
            Self::PairRef => "&(&Vec<u64>, &u64)",
            Self::BoxedPair => "Box<(&Vec<u64>, &u64)>",
            Self::CountedPair => "&Rc<(&Vec<u64>, &u64)>",
            Self::MaybePair => "Option<(&Vec<u64>, &u64)>",
            Self::Variant => "E",
            Self::Lists => "Vec<&Vec<u64>>",
            Self::Nums => "(Vec<&u64>, &Vec<u64>)",
        }
    }
}

/// The names in scope.
#[derive(Clone, Default)]
struct Scope {
    /// The places of numbers.
    nums: Vec<String>,
    /// The places of lists.
    lists: Vec<String>,
    /// Expressions of type `&Rc<B>`.
    handles: Vec<String>,
    /// The function values that take a list.
    list_fns: Vec<String>,
    /// The code can start tasks.
    tasks: bool,
}

impl Scope {
    /// Adds the handle `place`: `by` is the expression of type `&Rc<B>`.
    fn add_handle(&mut self, place: &str, by: String) {
        self.handles.push(by);
        self.lists.push(format!("{place}.v"));
        self.nums.push(format!("{place}.n"));
    }
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// The functions of the program that the code can call.
    fns: Vec<(String, Vec<Kind>)>,
    /// Most changes of a list go through a reference, not through a handle.
    through_refs: bool,
    /// The first parameter of each function holds two references.
    packed: bool,
}

/// The mark of a place that has a reference (`*p.0`). The text of the program
/// does not have it.
const REF: char = '*';

/// True if the list `place` is behind a reference.
fn is_ref(place: &str) -> bool {
    place.starts_with(['q', REF])
}

/// A reference to the place `place`: a name that starts with `q` is one, and
/// so is a place with the mark [`REF`].
fn reference(place: &str) -> String {
    if let Some(p) = place.strip_prefix(REF) {
        p.to_string()
    } else if place.starts_with('q') && !place.contains(['.', '[']) {
        place.to_string()
    } else {
        format!("&{place}")
    }
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// A reference to a list.
    fn list_ref(&mut self, sc: &Scope) -> String {
        reference(&self.rng.pick(&sc.lists))
    }

    /// A list that a statement changes.
    fn target(&mut self, sc: &Scope) -> String {
        let refs: Vec<String> = sc.lists.iter().filter(|v| is_ref(v)).cloned().collect();
        if self.through_refs && !refs.is_empty() && self.rng.chance(90) {
            self.rng.pick(&refs)
        } else {
            self.rng.pick(&sc.lists)
        }
    }

    /// A place of a number.
    fn num(&mut self, sc: &Scope) -> String {
        if sc.nums.is_empty() || self.rng.chance(40) {
            let v = self.rng.pick(&sc.lists);
            format!("{}[0]", v.trim_start_matches(REF))
        } else {
            self.rng.pick(&sc.nums)
        }
    }

    /// A new handle of an object in scope, or of a new object.
    fn handle(&mut self, sc: &Scope) -> String {
        if sc.handles.is_empty() {
            "new(5)".to_string()
        } else {
            format!("Rc.clone({})", self.rng.pick(&sc.handles))
        }
    }

    /// The values of a list and of a number, often of the same list.
    fn two(&mut self, sc: &Scope) -> String {
        let v = self.rng.pick(&sc.lists);
        let n = if self.rng.chance(60) {
            format!("&{v}[0]")
        } else {
            reference(&self.num(sc))
        };
        format!("{}, {n}", reference(&v))
    }

    /// An argument of kind `kind`.
    fn arg(&mut self, kind: Kind, depth: usize, sc: &Scope) -> String {
        match kind {
            Kind::List => self.list_ref(sc),
            Kind::Num => reference(&self.num(sc)),
            Kind::MaybeList => format!("Some({})", self.list_ref(sc)),
            Kind::Handle => self.handle(sc),
            Kind::HandleRef if sc.handles.is_empty() => "&new(6)".to_string(),
            Kind::HandleRef => self.rng.pick(&sc.handles),
            Kind::Holder => format!("K {{ h: {} }}", self.handle(sc)),
            Kind::Handles => format!("[{}]", self.handle(sc)),
            Kind::ListFn if !sc.list_fns.is_empty() && self.rng.chance(50) => {
                self.rng.pick(&sc.list_fns)
            }
            Kind::ListFn => self.closure(depth, sc),
            Kind::Pair => format!("({})", self.two(sc)),
            Kind::PairRef => format!("&({})", self.two(sc)),
            Kind::BoxedPair => format!("Box.new(({}))", self.two(sc)),
            Kind::CountedPair => format!("&Rc.new(({}))", self.two(sc)),
            Kind::MaybePair => format!("Some(({}))", self.two(sc)),
            Kind::Variant => format!("E.Two({})", self.two(sc)),
            Kind::Lists => format!("[{}, {}]", self.list_ref(sc), self.list_ref(sc)),
            Kind::Nums => {
                let (n, v) = (reference(&self.num(sc)), self.list_ref(sc));
                format!("([{n}], {v})")
            }
        }
    }

    /// A closure that takes a list.
    fn closure(&mut self, depth: usize, sc: &Scope) -> String {
        let q = self.name("q");
        let mut inner = sc.clone();
        inner.lists.push(q.clone());
        inner.lists.push(q.clone());
        let body = self.block(depth + 1, &inner);
        format!("|{q}: &Vec<u64>| {{ {body} }}")
    }

    /// The statements of a block at `depth`.
    fn block(&mut self, depth: usize, sc: &Scope) -> String {
        let mut sc = sc.clone();
        let n = 1 + self.rng.below(if depth == 0 { 3 } else { 2 });
        (0..n)
            .map(|_| self.stmt(depth, &mut sc))
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// A call of a function of the program.
    fn call(&mut self, depth: usize, sc: &Scope) -> String {
        let (f, kinds) = self.rng.pick(&self.fns.clone());
        let args: Vec<String> = kinds.iter().map(|&k| self.arg(k, depth, sc)).collect();
        format!("{f}({})", args.join(", "))
    }

    /// A statement with a new block.
    fn nested(&mut self, depth: usize, sc: &mut Scope) -> String {
        match self.rng.below(12) {
            0..=2 if sc.tasks => {
                let quiet = Scope {
                    tasks: false,
                    ..sc.clone()
                };
                let task = self.block(depth + 1, &quiet);
                let rest = self.block(depth + 1, sc);
                format!("scope {{ s => s.spawn(|| {{ {task} }})\n{rest} }}")
            }
            0..=1 => format!("run(|| {{ {} }})", self.block(depth + 1, sc)),
            2 => {
                let (a, body) = (self.num(sc), self.block(depth + 1, sc));
                format!("then(|| {{ {body} }}, {})", reference(&a))
            }
            3..=6 => {
                let (f, v) = (self.name("f"), self.list_ref(sc));
                let text = self.closure(depth, sc);
                sc.list_fns.push(f.clone());
                let run = self
                    .rng
                    .pick(&["@(", "list(@, ", "call(@, "])
                    .replace('@', &f);
                format!("let {f} = {text}\n{run}{v})")
            }
            7 => {
                let (q, v) = (self.name("q"), self.list_ref(sc));
                let mut inner = sc.clone();
                inner.lists.push(q.clone());
                let (clause, body) = (self.block(depth + 1, &inner), self.block(depth + 1, sc));
                format!(
                    "handle G {{ fn give({q}) {{ {clause}\nresume(()) }} }} in {{ {body}\ngive({v}) }}"
                )
            }
            8 => format!("for i in 0..2 {{ {} }}", self.block(depth + 1, sc)),
            _ => {
                let (n, a) = (self.num(sc), self.block(depth + 1, sc));
                format!(
                    "if {n} > 1 {{ {a} }} else {{ {} }}",
                    self.block(depth + 1, sc)
                )
            }
        }
    }

    /// One statement at `depth`.
    fn stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        match self.rng.below(100) {
            0..=6 => format!("print({})", self.num(sc)),
            7..=11 => {
                let (p, two) = (self.name("p"), self.two(sc));
                let kind = self
                    .rng
                    .pick(&["Rc.new((@))", "Box.new((@))", "(@)", "[(@)]"]);
                let at = if kind.starts_with('[') { "[0]" } else { "" };
                sc.lists.push(format!("{REF}{p}{at}.0"));
                sc.nums.push(format!("{REF}{p}{at}.1"));
                format!("let {p} = {}", kind.replace('@', &two))
            }
            12..=31 => {
                let q = self.name("q");
                let from = match self.rng.below(5) {
                    0 | 1 => format!("&{}[0]", self.rng.pick(&sc.lists)),
                    2 => format!("first({})", self.list_ref(sc)),
                    3 if !sc.handles.is_empty() => {
                        format!("first_of({})", self.rng.pick(&sc.handles))
                    }
                    _ => reference(&self.num(sc)),
                };
                sc.nums.push(q.clone());
                sc.nums.push(q.clone());
                format!("let {q} = {from}")
            }
            32..=35 => {
                let (q, from) = (self.name("q"), self.list_ref(sc));
                sc.lists.push(q.clone());
                format!("let {q} = {from}")
            }
            36..=39 => {
                let (w, from) = (self.name("w"), self.handle(sc));
                sc.add_handle(&w, format!("&{w}"));
                format!("let {w} = {from}")
            }
            40..=51 => format!("renew({})", reference(&self.target(sc))),
            52..=54 => {
                let (a, b) = (reference(&self.target(sc)), self.num(sc));
                format!("empty_and_read({a}, {})", reference(&b))
            }
            55..=57 => {
                let v = self.target(sc);
                if is_ref(&v) {
                    format!("{v}.push(3)")
                } else {
                    format!("{v} = [4]")
                }
            }
            58..=62 => format!("{} += 1", self.num(sc)),
            63..=65 if !sc.list_fns.is_empty() => {
                let (f, v) = (self.rng.pick(&sc.list_fns), self.list_ref(sc));
                format!("{f}({v})")
            }
            63..=78 if !self.fns.is_empty() => self.call(depth, sc),
            _ if depth < DEEP => self.nested(depth, sc),
            _ => format!("print({})", self.num(sc)),
        }
    }

    /// A function of the program, with random parameters.
    fn function(&mut self, tasks: bool) -> String {
        let packed = [
            Kind::Pair,
            Kind::PairRef,
            Kind::BoxedPair,
            Kind::CountedPair,
            Kind::MaybePair,
            Kind::Variant,
            Kind::Lists,
            Kind::Nums,
        ];
        let kinds = [
            Kind::List,
            Kind::List,
            Kind::Num,
            Kind::MaybeList,
            Kind::Handle,
            Kind::Handle,
            Kind::HandleRef,
            Kind::Holder,
            Kind::Handles,
            Kind::ListFn,
        ];
        let mut mine = Vec::new();
        if self.packed {
            mine.push(self.rng.pick(&packed));
        } else {
            mine.push(
                self.rng
                    .pick(&[Kind::Handle, Kind::HandleRef, Kind::Holder]),
            );
            mine.push(self.rng.pick(&kinds));
        }
        if self.rng.chance(50) {
            mine.push(self.rng.pick(&kinds));
        }
        let mut sc = Scope {
            tasks,
            ..Scope::default()
        };
        let (mut params, mut start) = (Vec::new(), Vec::new());
        for &k in &mine {
            let p = self.name(match k {
                Kind::List | Kind::Num => "q",
                _ => "p",
            });
            params.push(format!("{p}: {}", k.text()));
            match k {
                Kind::List => sc.lists.push(p),
                Kind::Num => sc.nums.push(p),
                Kind::MaybeList => {
                    let q = self.name("q");
                    start.push((format!("match {p} {{ Some({q}) => {{"), q, None));
                }
                Kind::MaybePair | Kind::Variant => {
                    let (q, n) = (self.name("q"), self.name("q"));
                    let pattern = if k == Kind::Variant {
                        format!("Two({q}, {n})")
                    } else {
                        format!("Some(({q}, {n}))")
                    };
                    start.push((format!("match {p} {{ {pattern} => {{"), q, Some(n)));
                }
                Kind::Pair | Kind::PairRef | Kind::BoxedPair | Kind::CountedPair => {
                    sc.lists.push(format!("{REF}{p}.0"));
                    sc.nums.push(format!("{REF}{p}.1"));
                }
                Kind::Lists => sc
                    .lists
                    .extend([format!("{REF}{p}[0]"), format!("{REF}{p}[1]")]),
                Kind::Nums => {
                    sc.nums.push(format!("{REF}{p}.0[0]"));
                    sc.lists.push(format!("{REF}{p}.1"));
                }
                Kind::Handle => sc.add_handle(&p, format!("&{p}")),
                Kind::HandleRef => sc.add_handle(&p, p.clone()),
                Kind::Holder => sc.add_handle(&format!("{p}.h"), format!("&{p}.h")),
                Kind::Handles => sc.add_handle(&format!("{p}[0]"), format!("&{p}[0]")),
                Kind::ListFn => sc.list_fns.push(p),
            }
        }
        let first = if sc.lists.is_empty() {
            String::new()
        } else {
            self.stmt(0, &mut sc)
        };
        let mut open = String::new();
        let mut close = String::new();
        for (text, q, n) in start {
            sc.lists.push(q);
            sc.nums.extend(n);
            open.push_str(&text);
            let rest = if text.contains("Two(") { "Nil" } else { "None" };
            close.insert_str(0, &format!(" }}, {rest} => () }}"));
        }
        let body = self.block(0, &sc);
        let name = self.name("h");
        self.fns.push((name.clone(), mine));
        format!(
            "fn {name}({}) {{ {first}\n{open}{body}{close} }}",
            params.join(", ")
        )
    }
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let tasks = rng.chance(25);
    let count = 1 + rng.below(2);
    let through_refs = rng.chance(60);
    let packed = rng.chance(50);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        fns: Vec::new(),
        through_refs,
        packed,
    };
    let fns: Vec<String> = (0..count).map(|_| writer.function(tasks)).collect();
    let mut sc = Scope {
        tasks,
        ..Scope::default()
    };
    let mut body = vec!["let w = new(1)".to_string()];
    sc.add_handle("w", "&w".to_string());
    if writer.rng.chance(50) {
        body.push("let u = new(2)".to_string());
        sc.add_handle("u", "&u".to_string());
    }
    if writer.rng.chance(40) {
        body.push("let v = [1, 2]".to_string());
        sc.lists.push("v".to_string());
    }
    for _ in 0..=writer.rng.below(2) {
        let next = if writer.rng.chance(75) {
            writer.call(0, &sc)
        } else {
            writer.stmt(0, &mut sc)
        };
        body.push(next);
    }
    let kind = if tasks { "tasks" } else { "no tasks" };
    let src = format!(
        "{HEAD}{}\nfn main() {{\n{}\n}}\n",
        fns.join("\n"),
        body.join("\n")
    );
    let kind = format!("{}{kind}", if packed { "packed, " } else { "" });
    (src.replace(REF, ""), kind)
}

#[test]
fn two_references_into_one_value_in_one_function_are_an_error() {
    let results = outcomes("SHARED_OBJECTS", 8000, program);
    assert_faults("SHARED_OBJECTS", &results);
}
