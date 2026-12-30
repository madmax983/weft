//! A differential test of the checker for stores through the results of
//! callbacks (hole hunt round 35).
//!
//! A function gets callbacks that give back a list of the caller, and it puts a
//! reference or a function value into the list: `m().push(a)`. The function does not know the
//! list, and the caller does not see the store. The value comes from a
//! parameter, from another callback, or from a list.
//!
//! The function can be generic: then its body does not see that a value of type
//! `T` holds a reference. Some programs put the statements into a closure that
//! the function gives back, into a second function on the way, or into a
//! closure of `main`.
//!
//! `CALLBACK_STORES_FROM` and `CALLBACK_STORES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes, Rng};
use std::fmt::Write as _;

/// The callees of each program.
const HEAD: &str = "fn call(f: fn()) { f() }
fn yes() -> bool { true }
fn put<T>(v: &Vec<T>, a: T) { v.push(a) }
fn last(v: &Vec<&u64>) { if v.len() > 0 { print(v[v.len() - 1]) } }
fn run(v: &Vec<fn()>) { if v.len() > 0 { let f = v[v.len() - 1]; f() } }
";

/// A callback that gives back a list: its type (`E` is the type of an element),
/// the result of a run (`@` is the name of the parameter), and a value (`P` is
/// the list).
const LISTS: [(&str, &str, &str); 6] = [
    ("fn() -> &Vec<E>", "@()", "|| &P"),
    ("fn() -> &Vec<E>", "@()", "|| &P"),
    (
        "fn() -> fn() -> &Vec<E>",
        "{ let q = @(); q() }",
        "|| || &P",
    ),
    ("fn() -> (&Vec<E>, u64)", "@().0", "|| (&P, 1)"),
    ("fn() -> (fn(), &Vec<E>)", "@().1", "|| (|| (), &P)"),
    ("fn(u64) -> &Vec<E>", "@(1)", "|z| &P"),
];

/// A source of a value: the type of the parameter, the value in the body (`@`
/// is the name of the parameter), the argument (`V` is the value).
const SOURCES: [(&str, &str, &str); 6] = [
    ("E", "@", "V"),
    ("E", "@", "V"),
    ("fn() -> E", "@()", "|| V"),
    ("(E, u64)", "@.0", "(V, 1)"),
    ("&Vec<E>", "@[0]", "&[V]"),
    ("Vec<E>", "@[0]", "[V]"),
];

/// The statements of one function.
struct Body {
    rng: Rng,
    /// The lists that the function can reach.
    lists: Vec<String>,
    /// The values that it can store.
    values: Vec<String>,
    /// The function that uses a list: `last` or `run`. `None` in a generic
    /// function.
    using: Option<&'static str>,
    /// The number of the next variable.
    next: usize,
}

impl Body {
    /// A statement at depth `depth`.
    fn statement(&mut self, depth: usize) -> String {
        let list = self.rng.pick(&self.lists.clone());
        let value = self.rng.pick(&self.values.clone());
        match self.rng.below(100) {
            0..35 => format!("{list}.push({value})"),
            35..50 => {
                let r = format!("r{}", self.next);
                self.next += 1;
                format!("let {r} = {list}; {r}.push({value})")
            }
            50..60 => format!("put({list}, {value})"),
            60..66 => format!("if {list}.len() > 0 {{ {list}[0] = {value} }}"),
            66..70 => format!("{list}.clear()"),
            70..76 => "h()".to_string(),
            76..82 => match self.using {
                Some(f) => format!("{f}({list})"),
                None => format!("print({list}.len())"),
            },
            _ if depth < 2 => {
                let body = self.statement(depth + 1);
                self.rng
                    .pick(&[
                        "{ @; () }",
                        "call(|| { @; () })",
                        "if yes() { @; () }",
                        "scope { s => s.spawn(|| { @; () }); () }",
                        "{ let c = || { @; () }; c() }",
                    ])
                    .replace('@', &body)
            }
            _ => "print(0)".to_string(),
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let generic = rng.chance(35);
    let code = rng.chance(30);
    let (element, using) = if code {
        ("fn()", "run")
    } else {
        ("&u64", "last")
    };
    let element_in = if generic { "T" } else { element };
    // The name, the type and the argument of each parameter.
    let mut params: Vec<(&str, String, String)> = Vec::new();
    let (mut lists, mut values) = (Vec::new(), Vec::new());
    for (name, percent) in [("m", 100), ("n", 35)] {
        if rng.chance(percent) {
            let (ty, run, value) = rng.pick(&LISTS);
            let place = if rng.chance(75) { "l" } else { "j" };
            params.push((name, ty.replace('E', element_in), value.replace('P', place)));
            lists.push(run.replace('@', name));
        }
    }
    for (name, percent) in [("a", 100), ("b", 35)] {
        if rng.chance(percent) {
            let (ty, run, value) = rng.pick(&SOURCES);
            let from = if rng.chance(75) { "p" } else { "o" };
            let v = if code {
                format!("|| print({from})")
            } else {
                rng.pick(&[from, if from == "p" { "&w[0]" } else { "&x[0]" }])
                    .to_string()
            };
            params.push((name, ty.replace('E', element_in), value.replace('V', &v)));
            values.push(run.replace('@', name));
        }
    }
    let h = rng.pick(&["|| ()", "|| ()", "|| w.clear()", "|| x.clear()"]);
    params.push(("h", "fn()".to_string(), h.to_string()));
    let mut body = Body {
        rng: Rng(rng.below(1 << 30) as u64),
        lists,
        values,
        using: (!generic).then_some(using),
        next: 0,
    };
    let n = 1 + rng.below(3);
    let mut all: Vec<String> = (0..n).map(|_| body.statement(0)).collect();
    if !generic && !code && rng.chance(6) {
        let list = rng.pick(&body.lists);
        all.push(format!("let own = [7]; {list}.push(&own[0])"));
    }
    all.push("()".to_string());
    let body = all.join("; ");
    let typed: Vec<String> = params.iter().map(|x| format!("{}: {}", x.0, x.1)).collect();
    let typed = typed.join(", ");
    let args: Vec<&str> = params.iter().map(|x| x.2.as_str()).collect();
    let args = args.join(", ");
    let names: Vec<&str> = params.iter().map(|x| x.0).collect();
    let ty = if generic { "<T>" } else { "" };
    let mut text = HEAD.to_string();
    let change = ["w.clear(); ", "x.clear(); ", "", "w.push(1); "];
    let (kind, run) = match rng.below(100) {
        0..45 => {
            let _ = writeln!(text, "fn g{ty}({typed}) {{ {body} }}");
            ("a function", format!("g({args})"))
        }
        45..70 => {
            let _ = writeln!(text, "fn mk{ty}({typed}) -> fn() {{ || {{ {body} }} }}");
            let between = if rng.chance(25) {
                rng.pick(&change)
            } else {
                ""
            };
            (
                "a made closure",
                format!("let z = mk({args}); {between}z()"),
            )
        }
        70..85 => {
            let _ = writeln!(text, "fn g{ty}({typed}) {{ {body} }}");
            let _ = writeln!(text, "fn up{ty}({typed}) {{ g({}) }}", names.join(", "));
            ("two functions", format!("up({args})"))
        }
        _ => {
            let lets: Vec<String> = params
                .iter()
                .map(|x| format!("let {} = {}; ", x.0, x.2))
                .collect();
            (
                "a closure of main",
                format!("{}let z = || {{ {body} }}; z()", lets.concat()),
            )
        }
    };
    let first = |v: &str| {
        if code {
            format!("|| print({v})")
        } else {
            v.to_string()
        }
    };
    let after = rng.pick(&change);
    let used = rng.pick(&["l", "l", "l", "j"]);
    let _ = writeln!(
        text,
        "fn main() {{ let w = [1, 2]; let x = [3, 4]; let c = 5; let p = &w[0]; let o = &x[0]; \
         let l: Vec<{element}> = [{}]; let j: Vec<{element}> = [{}]; {run}; {after}{using}(&{used}) }}",
        first("&c"),
        first("&c"),
    );
    if std::env::var_os("CALLBACK_STORES_PRINT").is_some() {
        eprintln!("{text}");
    }
    let kind = format!("{kind}{}", if generic { " (generic)" } else { "" });
    (text, kind)
}

#[test]
fn a_store_through_a_result_of_a_callback_reaches_the_caller() {
    let results = outcomes("CALLBACK_STORES", 3000, program);
    assert_sound("CALLBACK_STORES", &results);
    // The programs are not all clean and not all wrong.
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(faults * 20 > results.len(), "{faults} faults");
    assert!(accepted * 6 > results.len(), "{accepted} accepted");
}
