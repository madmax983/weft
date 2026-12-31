//! A differential test of the checker for values that hold references: lists,
//! trees, enums, options and tuples (hole hunt round 32).
//!
//! A function gets one or two such values, takes references out of them, and
//! changes a node through one reference while it uses another one. The caller
//! puts references to a node and to its parts into the values. A type that has
//! itself as a part (`enum L { End, More(&N, Vec<L>) }`) can hold more
//! references than its declaration shows.
//!
//! `REFERENCE_HOLDERS_FROM` and `REFERENCE_HOLDERS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes, Rng};
use std::fmt::Write as _;

/// The types and the callees of each program.
const HEAD: &str = "struct N { kids: Vec<N>, n: u64 }
enum L { End, More(&N, Vec<L>) }
enum T<X> { Nil, Cons(X, Vec<T<X>>) }
enum P { One(&N), Two(&N, &N), Run(fn() -> &N) }
enum Q { Qp(P), Ql(L), Qv(Vec<&N>) }
fn leaf(x: u64) -> N { let k = Vec.new(); N { kids: k, n: x } }
fn tree() -> N { let k = Vec.new(); k.push(leaf(1)); k.push(leaf(3)); N { kids: k, n: 2 } }
fn call(f: fn()) { f() }
";

/// A type that holds references.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Holder {
    One,
    List,
    Generic,
    Parts,
    Nested,
    Vector,
    Maybe,
    Pair,
    Vectors,
    Both,
    Maybes,
}

use Holder::{Both, Generic, List, Maybe, Maybes, Nested, One, Pair, Parts, Vector, Vectors};

/// The types. The lists come more often.
const HOLDERS: [Holder; 13] = [
    One, List, List, Generic, Parts, Parts, Nested, Vector, Maybe, Pair, Vectors, Both, Maybes,
];

impl Holder {
    /// The text of the type.
    const fn text(self) -> &'static str {
        match self {
            One => "&N",
            List => "L",
            Generic => "T<&N>",
            Parts => "P",
            Nested => "Q",
            Vector => "Vec<&N>",
            Maybe => "Option<&N>",
            Pair => "(&N, &N)",
            Vectors => "Vec<P>",
            Both => "(L, P)",
            Maybes => "Vec<Option<&N>>",
        }
    }
}

/// The generator of one program.
struct Gen {
    rng: Rng,
    /// The function has a parameter `h: fn()`.
    runs: bool,
    /// The number of the next variable.
    next: usize,
}

/// Code that uses the references with these names.
type Use<'a> = &'a mut dyn FnMut(&mut Gen, &[String]) -> String;

impl Gen {
    /// A new variable.
    fn var(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next)
    }

    /// A reference to a node, or to a part of it.
    fn reference(&mut self) -> String {
        let root = if self.rng.chance(85) { "t" } else { "u" };
        match self.rng.below(3) {
            0 => format!("&{root}"),
            1 => format!("&{root}.kids[0]"),
            _ => format!("&{root}.kids[{}]", self.rng.below(2)),
        }
    }

    /// A value of type `ty`.
    fn value(&mut self, ty: Holder, depth: usize) -> String {
        let a = self.reference();
        let b = self.reference();
        match ty {
            One => a,
            List | Generic => {
                let (more, end) = if ty == List {
                    ("More", "End")
                } else {
                    ("Cons", "Nil")
                };
                // `let a = Nil` has no known type.
                if depth > 1 || (depth == 1 && self.rng.chance(20)) {
                    return end.to_string();
                }
                let rest = self.value(ty, depth + 1);
                format!("{more}({a}, [{rest}])")
            }
            Parts => match self.rng.below(4) {
                0 => format!("One({a})"),
                1 => format!("Run(|| {a})"),
                _ => format!("Two({a}, {b})"),
            },
            Nested => match self.rng.below(3) {
                0 => format!("Qp({})", self.value(Parts, 0)),
                1 => format!("Ql({})", self.value(List, 0)),
                _ => format!("Qv([{a}, {b}])"),
            },
            Vector => format!("[{a}, {b}]"),
            Maybe => format!("Some({a})"),
            Pair => format!("({a}, {b})"),
            Vectors => format!("[{}, {}]", self.value(Parts, 0), self.value(Parts, 0)),
            Both => format!("({}, {})", self.value(List, 0), self.value(Parts, 0)),
            Maybes => format!("[Some({a}), Some({b})]"),
        }
    }

    /// Code that takes references out of `h` and uses them.
    fn open(&mut self, ty: Holder, h: &str, with: Use<'_>) -> String {
        let (a, b, c, d) = (self.var(), self.var(), self.var(), self.var());
        let one = std::slice::from_ref(&a);
        match ty {
            One => with(self, &[h.to_string()]),
            List | Generic => {
                let (more, end) = if ty == List {
                    ("More", "End")
                } else {
                    ("Cons", "Nil")
                };
                let (first, names) = match self.rng.below(10) {
                    0..3 => {
                        let body = with(self, one);
                        return format!(
                            "match {h} {{ {more}({a}, {b}) => {{ {body} }}, {end} => () }}"
                        );
                    }
                    3..8 => (String::new(), vec![a.clone(), c.clone()]),
                    _ => (with(self, one) + "; ", vec![c.clone()]),
                };
                let body = with(self, &names);
                format!(
                    "match {h} {{ {more}({a}, {b}) => {{ {first}if {b}.len() > 0 {{ \
                     match {b}[0] {{ {more}({c}, {d}) => {{ {body} }}, {end} => () }} }} }}, \
                     {end} => () }}"
                )
            }
            Parts => {
                let x = with(self, one);
                let y = with(self, &[b.clone(), c.clone()]);
                let r = self.var();
                let z = with(self, std::slice::from_ref(&r));
                format!(
                    "match {h} {{ One({a}) => {{ {x} }}, Two({b}, {c}) => {{ {y} }}, \
                     Run({d}) => {{ let {r} = {d}(); {z} }} }}"
                )
            }
            Nested => {
                let x = self.open(Parts, &a, with);
                let y = self.open(List, &b, with);
                let z = self.open(Vector, &c, with);
                format!(
                    "match {h} {{ Qp({a}) => {{ {x} }}, Ql({b}) => {{ {y} }}, \
                     Qv({c}) => {{ {z} }} }}"
                )
            }
            Vector => {
                let all = [format!("{h}[0]"), format!("{h}[1]")];
                let n = 1 + self.rng.below(2);
                with(self, &all[..n])
            }
            Maybe => format!(
                "match {h} {{ Some({a}) => {{ {} }}, None => () }}",
                with(self, one)
            ),
            Pair => with(self, &[format!("{h}.0"), format!("{h}.1")]),
            Vectors => {
                let x = self.open(Parts, &a, with);
                let y = self.open(Parts, &b, with);
                format!("let {a} = {h}[0]; {x}; let {b} = {h}[1]; {y}")
            }
            Both => {
                let x = self.open(List, &format!("{h}.0"), with);
                let y = self.open(Parts, &format!("{h}.1"), with);
                format!("{x}; {y}")
            }
            Maybes => {
                let body = with(self, &[a.clone(), b.clone()]);
                format!(
                    "match {h}[0] {{ Some({a}) => {{ match {h}[1] {{ Some({b}) => {{ {body} }}, \
                     None => () }} }}, None => () }}"
                )
            }
        }
    }

    /// Statements that change and read the nodes behind `names`.
    fn acts(&mut self, names: &[String]) -> String {
        let mut out = Vec::new();
        for _ in 0..=self.rng.below(3) {
            let simple = [
                "@.kids.clear()",
                "@.kids.push(leaf(9))",
                "print(@.n)",
                "print(@.kids.len())",
            ];
            let form = self.rng.pick(&[
                "A",
                "A",
                "A",
                "print(@.n)",
                "print(@.n)",
                "@.n += 1",
                "for z in &@.kids { print(z.n) }",
                "if @.kids.len() > 0 { let E = &@.kids[0]; A; print(E.n) }",
                "scope { s => s.spawn(|| { A; () }); B; () }",
                "call(|| { A; () })",
            ]);
            let (x, y) = (self.rng.pick(names), self.rng.pick(names));
            let a = self.rng.pick(&simple).replace('@', &x);
            let b = self.rng.pick(&simple).replace('@', &y);
            let (at, e) = (self.rng.pick(names), self.var());
            // `A`, `B`, `E` and `@` are in no other word of the forms.
            let text: String = form
                .chars()
                .map(|c| match c {
                    'A' => a.clone(),
                    'B' => b.clone(),
                    'E' => e.clone(),
                    '@' => at.clone(),
                    c => c.to_string(),
                })
                .collect();
            out.push(text);
            if self.runs && self.rng.chance(20) {
                out.push("h()".to_string());
            }
        }
        out.push("()".to_string());
        out.join("; ")
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut g = Gen {
        rng: Rng(seed),
        runs: false,
        next: 0,
    };
    let count = if g.rng.chance(35) { 2 } else { 1 };
    // The name, the type and the value of each parameter.
    let mut params: Vec<(String, String, String)> = Vec::new();
    let mut types = Vec::new();
    for i in 0..count {
        let ty = g.rng.pick(&HOLDERS);
        // `Run` gives a `&fn()` behind a reference, and code cannot call it.
        let plain = matches!(ty, List | Generic | Vector | Maybe | Pair | Maybes);
        let by = if plain && g.rng.chance(40) { "&" } else { "" };
        let value = g.value(ty, 0);
        params.push((
            format!("a{i}"),
            format!("{by}{}", ty.text()),
            format!("{by}{value}"),
        ));
        types.push(ty);
    }
    if g.rng.chance(30) {
        g.runs = true;
        let run = g.rng.pick(&[
            "|| t.kids.clear()",
            "|| t.kids.push(leaf(8))",
            "|| print(t.n)",
            "|| u.kids.clear()",
        ]);
        params.push(("h".into(), "fn()".into(), run.into()));
    }
    let body = if count == 2 && g.rng.chance(50) {
        let second = types[1];
        g.open(types[0], "a0", &mut |g, first| {
            let first = first.to_vec();
            g.open(second, "a1", &mut |g, more| {
                g.acts(&[&first, more].concat())
            })
        })
    } else {
        let all: Vec<String> = types
            .iter()
            .enumerate()
            .map(|(i, &ty)| g.open(ty, &format!("a{i}"), &mut Gen::acts))
            .collect();
        all.join("; ")
    };
    let list: Vec<String> = params.iter().map(|x| format!("{}: {}", x.0, x.1)).collect();
    let list = list.join(", ");
    let names: Vec<&str> = params.iter().map(|x| x.0.as_str()).collect();
    let names = names.join(", ");
    let args: Vec<&str> = params.iter().map(|x| x.2.as_str()).collect();
    let args = args.join(", ");
    let lets: Vec<String> = params
        .iter()
        .map(|x| format!("let {} = {}; ", x.0, x.2))
        .collect();
    let lets = lets.concat();
    let mut text = HEAD.to_string();
    let function = format!("fn g({list}) {{ {body}; () }}\n");
    let (kind, run) = match g.rng.below(100) {
        0..35 => {
            text += &function;
            ("a function", format!("g({args})"))
        }
        35..50 => {
            text += &function;
            ("a function with variables", format!("{lets}g({names})"))
        }
        50..65 => {
            let _ = writeln!(text, "fn mk({list}) -> fn() {{ || {{ {body}; () }} }}");
            ("a made closure", format!("let z = mk({args}); z()"))
        }
        65..80 => {
            text += &function;
            let _ = writeln!(text, "fn up({list}) {{ g({names}) }}");
            ("two functions", format!("up({args})"))
        }
        80..90 => ("main", format!("{lets}{body}")),
        _ => (
            "a closure of main",
            format!("{lets}let z = || {{ {body}; () }}; z()"),
        ),
    };
    let _ = writeln!(
        text,
        "fn main() {{ let t = tree(); let u = tree(); {run}; print(t.n) }}"
    );
    if std::env::var_os("REFERENCE_HOLDERS_PRINT").is_some() {
        eprintln!("{text}");
    }
    (text, kind.to_string())
}

#[test]
fn a_value_that_holds_references_keeps_them_apart() {
    let results = outcomes("REFERENCE_HOLDERS", 3000, program);
    assert_sound("REFERENCE_HOLDERS", &results);
    // The programs are not all clean and not all wrong.
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(faults * 10 > results.len(), "{faults} faults");
    assert!(accepted * 5 > results.len(), "{accepted} accepted");
}
