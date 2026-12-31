//! A differential test of the checker for references that are deep in the
//! arguments of a call (hole hunt round 35).
//!
//! An argument is a reference (or a function value) in up to three shapes, one
//! in the other: `Vec<&Vec<&u64>>`, `(&(&Vec<u64>, u64), u64)`,
//! `Option<&Vec<&u64>>`, `fn() -> &Vec<&u64>`. The function changes a list
//! through one argument and uses another one. It sees them as separate places:
//! the caller must see that they overlap.
//!
//! Some programs put the statements into a closure that the function gives
//! back, into a second function on the way, or into a closure of `main`.
//!
//! `NESTED_ARGUMENTS_FROM` and `NESTED_ARGUMENTS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes, Rng};
use std::fmt::Write as _;

/// The callees of each program.
const HEAD: &str = "fn call(f: fn()) { f() }
fn yes() -> bool { true }
fn show(v: &Vec<&u64>) { if v.len() > 0 { print(v[0]) } }
";

/// A shape around a value: its type (`E` is the type of the value), the way to
/// the value (`@` is the name of the parameter), and the argument (`V` is the
/// value).
const SHAPES: [(&str, &str, &str); 9] = [
    ("&Vec<E>", "@[0]", "&[V]"),
    ("&Vec<E>", "@[0]", "&[V]"),
    ("Vec<E>", "@[0]", "[V]"),
    ("Vec<E>", "@[0]", "[V]"),
    ("(E, u64)", "@.0", "(V, 1)"),
    ("&(E, u64)", "@.0", "&(V, 1)"),
    ("&(u64, E)", "@.1", "&(1, V)"),
    ("Option<E>", "?", "Some(V)"),
    ("fn() -> E", "@()", "|| V"),
];

/// The value in the shapes: a type, a value that uses `w`, one that uses `x`,
/// and the statements (`@` is the way to the value).
type Leaf = (
    &'static str,
    &'static str,
    &'static str,
    &'static [&'static str],
);

/// The values ([`Leaf`]).
const LEAVES: [Leaf; 5] = [
    (
        "&Vec<u64>",
        "&w",
        "&x",
        &["@.clear()", "@.clear()", "@.push(1)", "print(@.len())"],
    ),
    ("&u64", "&w[0]", "&x[0]", &["print(@)"]),
    ("&u64", "p", "r", &["print(@)", "let k = @; print(k)"]),
    (
        "&Vec<&u64>",
        "&l",
        "&j",
        &["show(@)", "@.push(~)", "@.push(~)"],
    ),
    (
        "fn()",
        "|| w.clear()",
        "|| print(p)",
        &["{ let k = @; k() }"],
    ),
];

/// A parameter of the function.
struct Param {
    name: &'static str,
    ty: String,
    value: String,
    /// The code before and after a statement that uses the value.
    around: (String, String),
    /// The way to the value in the statement.
    path: String,
    /// The value is a `&u64`.
    element: bool,
    uses: &'static [&'static str],
}

/// The parameter `name` with a value of `leaf` in random shapes.
fn param(rng: &mut Rng, name: &'static str, leaf: Leaf) -> Param {
    let (ty, own, other, uses) = leaf;
    let value = if rng.chance(75) { own } else { other };
    let (mut ty, mut value) = (ty.to_string(), value.to_string());
    let depth = rng.pick(&[0, 1, 1, 2, 2, 2, 3]);
    // The ways to the value, each with true if the value there has a copy.
    let mut ways = Vec::new();
    let mut copy = true;
    for _ in 0..depth {
        let (t, way, v) = rng.pick(&SHAPES);
        ty = t.replace('E', &ty);
        value = v.replace('V', &value);
        copy = t.starts_with(['&', 'f']) || (copy && !t.starts_with("Vec"));
        ways.push((way, copy));
    }
    let (mut before, mut after, mut path) = (String::new(), String::new(), name.to_string());
    for (i, (way, copy)) in ways.iter().rev().enumerate() {
        // A match and a call use a variable: a match of a part gives a
        // reference to the value.
        if ["?", "@()"].contains(way) && *copy && path != name {
            let _ = write!(before, "{{ let {name}{i} = {path}; ");
            after.insert_str(0, "; () }");
            path = format!("{name}{i}");
        }
        if *way == "?" {
            let _ = write!(before, "match {path} {{ Some({name}v{i}) => {{ ");
            after.insert_str(0, "; () }, None => () }");
            path = format!("{name}v{i}");
        } else {
            path = way.replace('@', &path);
        }
    }
    Param {
        name,
        ty,
        value,
        around: (before, after),
        path,
        element: leaf.0 == "&u64",
        uses,
    }
}

/// A statement of the function at depth `depth`.
fn statement(rng: &mut Rng, params: &[Param], depth: usize) -> String {
    if depth < 2 && rng.chance(25) {
        let body = statement(rng, params, depth + 1);
        return rng
            .pick(&[
                "{ @; () }",
                "call(|| { @; () })",
                "if yes() { @; () }",
                "scope { s => s.spawn(|| { @; () }); () }",
                "{ let c = || { @; () }; c() }",
            ])
            .replace('@', &body);
    }
    let p = &params[rng.below(params.len())];
    let mut text = rng.pick(p.uses).replace('@', &p.path);
    if text.contains('~') {
        let elements: Vec<&Param> = params.iter().filter(|q| q.element).collect();
        if elements.is_empty() {
            text = format!("print({}.len())", p.path);
        } else {
            let q = elements[rng.below(elements.len())];
            text = format!("{}{}{}", q.around.0, text.replace('~', &q.path), q.around.1);
        }
    }
    format!("{}{text}{}", p.around.0, p.around.1)
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut params = Vec::new();
    for (name, percent) in [("a", 100), ("b", 100), ("c", 40)] {
        if rng.chance(percent) {
            let leaf = match name {
                "a" => LEAVES[rng.pick(&[0, 0, 4])],
                _ => rng.pick(&LEAVES),
            };
            params.push(param(&mut rng, name, leaf));
        }
    }
    if rng.chance(50) {
        params.reverse();
    }
    let n = 1 + rng.below(4);
    let mut all: Vec<String> = (0..n).map(|_| statement(&mut rng, &params, 0)).collect();
    all.push("()".to_string());
    let body = all.join("; ");
    let typed: Vec<String> = params
        .iter()
        .map(|x| format!("{}: {}", x.name, x.ty))
        .collect();
    let typed = typed.join(", ");
    let args: Vec<&str> = params.iter().map(|x| x.value.as_str()).collect();
    let args = args.join(", ");
    let names: Vec<&str> = params.iter().map(|x| x.name).collect();
    let mut text = HEAD.to_string();
    let change = ["w.clear(); ", "x.clear(); ", "", ""];
    let (kind, run) = match rng.below(100) {
        0..50 => {
            let _ = writeln!(text, "fn g({typed}) {{ {body} }}");
            ("a function", format!("g({args})"))
        }
        50..65 => {
            let _ = writeln!(text, "fn mk({typed}) -> fn() {{ || {{ {body} }} }}");
            let between = rng.pick(&change);
            (
                "a made closure",
                format!("let z = mk({args}); {between}z()"),
            )
        }
        65..80 => {
            let _ = writeln!(text, "fn g({typed}) {{ {body} }}");
            let _ = writeln!(text, "fn up({typed}) {{ g({}) }}", names.join(", "));
            ("two functions", format!("up({args})"))
        }
        80..90 => (
            "a closure of main with parameters",
            format!("let z = |{typed}| {{ {body} }}; z({args})"),
        ),
        _ => {
            let lets: Vec<String> = params
                .iter()
                .map(|x| format!("let {}: {} = {}; ", x.name, x.ty, x.value))
                .collect();
            (
                "a closure of main",
                format!("{}let z = || {{ {body} }}; z()", lets.concat()),
            )
        }
    };
    let after = rng.pick(&change);
    let used = rng.pick(&[
        "",
        "",
        "; print(p)",
        "; show(&l)",
        "; show(&l)",
        "; show(&j)",
    ]);
    let _ = writeln!(
        text,
        "fn main() {{ let w = [1, 2]; let x = [3, 4]; let p = &w[0]; let r = &x[0]; \
         let l: Vec<&u64> = [{}]; let j: Vec<&u64> = [{}]; {run}; {after}(){used} }}",
        rng.pick(&["p", "r", ""]),
        rng.pick(&["r", ""]),
    );
    if std::env::var_os("NESTED_ARGUMENTS_PRINT").is_some() {
        eprintln!("{text}");
    }
    (text, kind.to_string())
}

#[test]
fn the_caller_sees_each_reference_in_an_argument() {
    let results = outcomes("NESTED_ARGUMENTS", 3000, program);
    assert_sound("NESTED_ARGUMENTS", &results);
    // The programs are not all clean and not all wrong.
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(faults * 20 > results.len(), "{faults} faults");
    assert!(accepted * 8 > results.len(), "{accepted} accepted");
}
