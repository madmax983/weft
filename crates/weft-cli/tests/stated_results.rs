//! A differential test of the checker for results with stated places, and for
//! parallel chains over items that hold references.
//!
//! The items of a list hold references. A result `&T in v[]` holds only the
//! item, and the references in the item are behind it. The programs change
//! the lists that the references point into, store references through a
//! result, and read. A reference that a run reads after a change must be an
//! error of the checker.
//!
//! `STATED_RESULTS_FROM` and `STATED_RESULTS_COUNT` select other seeds, and
//! also `CHAIN_ITEMS_FROM` and `CHAIN_ITEMS_COUNT` (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the functions of each program.
const HEAD: &str = "struct P<T> { x: u64, d: Vec<u64>, r: T }
struct Q<T> { p: P<T>, v: Vec<T> }
struct S<T> { r: T, n: u64 }
effect A { fn a(k: u64) -> u64 }
fn it(v: &Vec<P<&u64>>) -> &P<&u64> in v[] { &v[0] }
fn gt<T>(v: &Vec<T>) -> &T in v[] { &v[0] }
fn two<T>(v: &Vec<T>, w: &Vec<T>) -> (&T in v[], &T in w[]) { (&v[0], &w[0]) }
fn swp<T>(v: &Vec<T>, w: &Vec<T>) -> (&T in w[], &T in v[]) { (&w[0], &v[0]) }
fn opt<T>(v: &Vec<T>) -> Option<&T> { Some(&v[0]) }
fn pair<T>(v: &Vec<T>, t: T) -> (&T in v[], T) { (&v[0], t) }
fn fld<T>(p: &P<T>) -> &T in p.r { &p.r }
fn inn<T>(q: &Q<T>) -> &P<T> in q.p { &q.p }
fn chain<T>(q: &Q<T>) -> &T in q.p.r { fld(inn(q)) }
fn wild(v: &Vec<P<&u64>>) -> &u64 in v.. { v[0].r }
fn deep(p: &P<&u64>) -> &u64 in p.d[] { &p.d[0] }
fn show(p: &P<&u64>) { print(p.r) }
fn set(p: &P<&u64>, r: &u64) / mut(p.r) { p.r = r }
fn selfr(p: &P<&u64>) / mut(p.r) { p.r = deep(p) }
fn mk<T>(r: T) -> P<T> { P { x: 1, d: [9], r: r } }
fn pick<T>(a: T, b: T) -> T { if random() % 2 == 0 { a } else { b } }
fn run(f: fn()) { f() }
fn hf() { if random() % 3 == 0 { fail(\"h\") }; () }
";

/// The locals of each program.
const LOCALS: &str = "  let u: Vec<u64> = [1]; let w: Vec<u64> = [2]
  let ps = [mk(&w[0]), mk(&w[0])]
  let qs = [mk(&u[0]), mk(&u[0])]
  let q = Q { p: mk(&w[0]), v: [&w[0]] }
";

/// Text with the holes `{0}` and `{1}`.
fn fill(text: &str, parts: &[&str]) -> String {
    let mut out = text.to_string();
    for (i, p) in parts.iter().enumerate() {
        out = out.replace(&format!("{{{i}}}"), p);
    }
    out
}

/// The names that the code at a place can use.
#[derive(Clone, Default)]
struct Names {
    /// The references to items (`&P<&u64>`).
    items: Vec<String>,
    /// The references into a list (`&u64`).
    refs: Vec<String>,
    /// The references to a reference (`&&u64`).
    behind: Vec<String>,
}

/// Makes the statements of a program with calls that give references back.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The names in scope.
    names: Names,
    /// The count of the names of the program.
    count: usize,
}

impl Writer<'_> {
    /// A new name.
    fn name(&mut self) -> String {
        self.count += 1;
        format!("a{}", self.count)
    }

    /// An item: a local with a result, or a place.
    fn item(&mut self) -> String {
        if !self.names.items.is_empty() && self.rng.chance(70) {
            return self.rng.pick(&self.names.items);
        }
        self.rng.pick(&["ps[0]", "qs[0]", "q.p"]).to_string()
    }

    /// A reference to an item, as an argument.
    fn item_ref(&mut self) -> String {
        let p = self.item();
        if p.starts_with('a') {
            p
        } else {
            format!("&{p}")
        }
    }

    /// A list of items.
    fn list(&mut self) -> &'static str {
        self.rng.pick(&["ps", "qs"])
    }

    /// A reference into a list.
    fn reference(&mut self) -> String {
        if !self.names.refs.is_empty() && self.rng.chance(33) {
            return self.rng.pick(&self.names.refs);
        }
        match self.rng.below(7) {
            0 => "&u[0]".to_string(),
            1 => "&w[0]".to_string(),
            2 => format!("&{}.d[0]", self.item()),
            3 => format!("{}.r", self.item()),
            4 => format!("deep({})", self.item_ref()),
            5 => format!("wild(&{})", self.list()),
            _ => "q.v[0]".to_string(),
        }
    }

    /// A `let` with the result of a call.
    fn result(&mut self) -> String {
        let (a, b) = (self.name(), self.name());
        let (l, m) = (self.list(), self.list());
        match self.rng.below(11) {
            0 | 1 => {
                let f = self.rng.pick(&["it", "gt"]);
                self.names.items.push(a.clone());
                format!("let {a} = {f}(&{l})")
            }
            2 => {
                self.names.items.push(a.clone());
                format!("let {a} = {l}.get(0)")
            }
            3 | 4 => {
                let f = self.rng.pick(&["two", "swp"]);
                self.names.items.extend([a.clone(), b.clone()]);
                format!("let ({a}, {b}) = {f}(&{l}, &{m})")
            }
            5 => {
                self.names.items.push(a.clone());
                format!("let {a} = inn(&q)")
            }
            6 => {
                let p = self.item_ref();
                self.names.behind.push(a.clone());
                format!("let {a} = fld({p})")
            }
            7 => {
                let call = self.rng.pick(&["chain(&q)", "gt(&q.v)", "q.v.get(0)"]);
                self.names.behind.push(a.clone());
                format!("let {a} = {call}")
            }
            8 => {
                let r = self.reference();
                self.names.behind.push(a.clone());
                self.names.refs.push(b.clone());
                format!("let ({a}, {b}) = pair(&q.v, {r})")
            }
            9 => {
                let p = self.rng.pick(&["&ps[0]", "&qs[0]", "&q.p"]);
                self.names.items.push(a.clone());
                format!("let {a} = {p}")
            }
            _ => {
                let r = self.reference();
                self.names.refs.push(a.clone());
                format!("let {a} = {r}")
            }
        }
    }

    /// A change of a list.
    fn change(&mut self) -> String {
        let p = self.item();
        let text = self.rng.pick(&[
            "u.clear()",
            "w.clear()",
            "u = [7]",
            "w.push(1)",
            "ps[0].d.clear()",
            "q.p.d = [6]",
            "q.v.clear(); q.v.push(&w[0])",
            "ps = [mk(&w[0])]",
            "qs.push(mk(&u[0]))",
            "{0}.d.clear(); {0}.d.push(3)",
        ]);
        fill(text, &[&p])
    }

    /// A store of a reference in an item.
    fn store(&mut self) -> String {
        let (p, r) = (self.item(), self.reference());
        let arg = if p.starts_with('a') {
            p.clone()
        } else {
            format!("&{p}")
        };
        let text = self.rng.pick(&[
            "{0}.r = {1}",
            "set({2}, {1})",
            "selfr({2})",
            "{0}.r = &{0}.d[0]",
            "q.v[0] = {1}",
            "q.v.push({1})",
        ]);
        fill(text, &[&p, &r, &arg])
    }

    /// A read.
    fn read(&mut self) -> String {
        let p = self.item();
        match self.rng.below(6) {
            0 => format!("print({p}.r)"),
            1 => format!("show({})", self.item_ref()),
            2 => format!("print({p}.x)"),
            3 | 4 if !self.names.refs.is_empty() => {
                format!("print({})", self.rng.pick(&self.names.refs))
            }
            _ if !self.names.behind.is_empty() => {
                format!("print({})", self.rng.pick(&self.names.behind))
            }
            _ => format!("print({p}.r)"),
        }
    }

    /// One statement at depth `depth`.
    fn stmt(&mut self, depth: usize) -> String {
        match self.rng.below(if depth > 1 { 19 } else { 24 }) {
            0..=7 => self.result(),
            8..=11 => self.change(),
            12..=15 => self.store(),
            16..=18 => self.read(),
            k => {
                let outer = self.names.clone();
                let a = self.name();
                if k == 23 {
                    self.names.items.push(a.clone());
                }
                let count = self.rng.pick(&[1, 2, 2, 3]);
                let code: Vec<String> = (0..count).map(|_| self.stmt(depth + 1)).collect();
                let code = code.join("; ");
                self.names = outer;
                match k {
                    19 | 20 => format!("if random() % 2 == 0 {{ {code}; () }}"),
                    21 => format!("for i in 0..2 {{ {code}; () }}"),
                    22 => format!("run(|| {{ {code}; () }})"),
                    _ => {
                        let l = self.list();
                        format!(
                            "match opt(&{l}) {{ Some({a}) => {{ {code}; print({a}.r) }}, \
                             None => {{}} }}"
                        )
                    }
                }
            }
        }
    }
}

/// The program of `seed` with calls that give references back.
fn results(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let count = 3 + rng.below(5);
    let mut writer = Writer {
        rng: &mut rng,
        names: Names::default(),
        count: 0,
    };
    let mut code: Vec<String> = (0..count).map(|_| writer.stmt(0)).collect();
    let names = writer.names.clone();
    let ends = names.items.iter().map(|x| format!("print({x}.r)"));
    let others = names.refs.iter().chain(&names.behind);
    for end in ends.chain(others.map(|x| format!("print({x})"))) {
        if writer.rng.chance(35) {
            code.push(end);
        }
    }
    let text = format!("{HEAD}fn main() {{\n{LOCALS}  {}\n}}\n", code.join("\n  "));
    (text, "results".to_string())
}

/// The statements of a step of a chain, for the item `p`.
const STEPS: &[&str] = &[
    "print(u[0])",
    "p.r = &p.d[0]",
    "p.r = &p.d[0]",
    "p.d.push(1)",
    "p.d = [3]",
    "print(p.r)",
    "hf()",
    "p.d.clear(); p.d.push(2)",
    "show(p)",
    "selfr(p)",
    "handle Fail { fn fail(m) { } } in { let o = p.r; p.r = &p.d[0]; hf(); p.r = o }",
    "handle A { fn a(k) { p.d.clear(); p.d.push(1); resume(1) } } in { print(A.a(1)) }",
    "let z = p.r; p.r = &p.d[0]; p.r = z",
    "run(|| { p.d.push(7) })",
    "p.x += 1",
];

/// The values of a step, for the item `p`.
const VALUES: &[&str] = &[
    "p.r",
    "p.r",
    "&p.d[0]",
    "&u[0]",
    "pick(p.r, &w[0])",
    "pick(&p.d[0], &w[0])",
];

/// The statements of a step.
fn step(rng: &mut Rng) -> String {
    let mut code = String::new();
    for _ in 0..rng.below(4) {
        code.push_str(rng.pick(STEPS));
        code.push_str("; ");
    }
    code
}

/// A chain that gives the local `a` a list or a reference, or no local. Also
/// a read of the local.
fn chain(rng: &mut Rng, a: &str) -> (String, Option<String>) {
    let (code, value) = (step(rng), rng.pick(VALUES));
    let list = "ps.par_iter()";
    let each = |x: &str| Some(format!("for e in {a} {{ {x} }}"));
    match rng.below(8) {
        0..=2 => (format!("{list}.for_each(|p| {{ {code}() }})"), None),
        3 | 4 => (
            format!("let {a}: Vec<&u64> = {list}.map(|p| {{ {code}{value} }}).collect()"),
            each("print(e)"),
        ),
        5 => (
            format!("let {a} = {list}.map(|p| {{ {code}S {{ r: {value}, n: 1 }} }}).collect()"),
            each("print(e.r)"),
        ),
        6 => (
            format!(
                "let {a}: Vec<fn()> = {list}.map(|p| {{ {code}let y = {value}; \
                 || print(y) }}).collect()"
            ),
            Some(format!(
                "match {a}.pop() {{ Some(f) => f(), None => {{}} }}"
            )),
        ),
        _ => {
            let join = rng.pick(&["pick", "|a, b| a", "|a, b| { hf(); b }"]);
            let start = rng.pick(&["&w[0]", "&u[0]", "&ps[0].d[0]"]);
            (
                format!("let {a} = {list}.map(|p| {{ {code}{value} }}).reduce({start}, {join})"),
                Some(format!("print({a})")),
            )
        }
    }
}

/// The program of `seed` with parallel chains.
fn chains(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut reads = vec!["for p in ps { print(p.r) }".to_string()];
    let mut code = Vec::new();
    for i in 0..2 + rng.below(4) {
        if i == 0 || rng.chance(50) {
            let (text, read) = chain(&mut rng, &format!("c{i}"));
            code.push(text);
            reads.extend(read);
        } else {
            let change = rng.pick(&[
                "u.clear(); u.push(4)",
                "w = [6]",
                "w.push(1)",
                "ps[0].d = [7]",
                "ps = [mk(&w[0])]",
                "ps[0].r = &w[0]",
                "ps[0].r = &qs[0].d[0]",
                "qs.clear()",
            ]);
            code.push(change.to_string());
        }
        if rng.chance(20) {
            code.push(rng.pick(&reads));
        }
    }
    code.push(rng.pick(&reads));
    code.push(rng.pick(&reads));
    let code = code.join("\n  ");
    let text = format!(
        "{HEAD}fn go() {{\n{LOCALS}  {code}\n}}\n\
         fn main() {{ handle Fail {{ fn fail(m) {{ print(m) }} }} in {{ go() }} }}\n"
    );
    (text, "chains".to_string())
}

/// Runs the test `name` with the programs of `program`. The checker accepts at
/// least `least` of 100.
fn differential(name: &str, count: u64, least: usize, program: fn(u64) -> (String, String)) {
    let results = outcomes(name, count, program);
    assert_faults(name, &results);
    let accepted = results.iter().filter(|x| !x.1.rejected).count();
    assert!(accepted * 100 > results.len() * least, "{accepted}");
}

#[test]
fn a_read_of_a_lost_reference_through_a_result_is_an_error() {
    differential("STATED_RESULTS", 2000, 30, results);
}

#[test]
fn a_read_of_a_lost_reference_from_a_chain_is_an_error() {
    differential("CHAIN_ITEMS", 1200, 15, chains);
}
