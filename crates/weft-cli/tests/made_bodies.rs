//! A differential test of the checker for a function body that moves into a
//! closure that the function gives back (hole hunt round 30).
//!
//! Each program is a small base program. A line `unit NAME(PARAMS) { BODY }`
//! is a function with no result, and `«NAME(ARGS)»` is a call of it. The test
//! gives some units a new form: `fn NAME(PARAMS) -> fn() { || { BODY } }`, or a
//! second function that makes a closure with the call. Each call then runs the
//! closure at once. The program does the same as before, so a fault of the
//! base program stays a fault. The checker finds it only with the summary of
//! the closure: the maker does not know the values, and the node that runs the
//! closure does not know its body.
//!
//! `MADE_BODIES_FROM` and `MADE_BODIES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};
use std::fmt::Write as _;

/// The types and the callees of each program.
const HEAD: &str = "struct Buf { items: Vec<u64> }
fn eat(b: Buf) { print(b.items.len()) }
fn call(f: fn()) { f() }
fn wrap(f: fn()) -> fn() { || { f() } }
";

/// The units.
const UNITS: &str = "unit held<T>(f: fn() -> T, g: fn(), u: fn(T)) { let r = f(); g(); u(r) }
unit some<T>(f: fn() -> T, g: fn(), u: fn(T)) { let o = Some(f()); g(); match o { Some(r) => u(r), None => () } }
unit again<T>(f: fn() -> T, g: fn(), u: fn(T)) { f(); let r = f(); g(); u(r) }
unit stores<T>(f: fn() -> T, g: fn(), l: &Vec<T>) { l.push(f()); g() }
unit across(b: &Vec<u64>, f: fn(), g: fn()) { f(); let r = &b[0]; g(); print(r) }
unit task(f: fn(), g: fn()) { scope { s => s.spawn(f); g(); () } }
unit reads(b: &Vec<u64>, g: fn()) { scope { s => s.spawn(|| print(b.len())); g(); () } }
unit clears(s: &Vec<&Vec<&Vec<u64>>>) { s[0][0].clear() }
unit clears4(s: &Vec<&Vec<&Vec<&Vec<u64>>>>) { s[0][0][0].clear() }
unit both(f: fn(), g: fn()) { f(); g() }
unit twice(h: fn()) { «both(h, h)» }
unit twice2(h: fn()) { «both(|| h(), || h())» }
unit twice3(h: fn()) { let c = || h(); let d = || h(); «both(c, d)» }
unit slot(u: &Vec<u64>, f: fn(&Vec<&Vec<u64>>)) { let s = [u]; f(&s) }
unit up(u: &Vec<u64>, f: fn(&Vec<&Vec<u64>>)) { «slot(u, f)» }
unit deep(v: &Vec<u64>) { let s = [v]; let t = [&s]; let a = v.get(0); «clears(&t)»; print(a) }
";

/// The `main` of programs that have a fault.
const FAULTY: [&str; 23] = [
    "let b = [1]; «reads(&b, || { b.clear(); b.push(2) })»",
    "let b = [1]; «held(|| b.get(0), || { b.clear(); b.push(2) }, |r| print(r))»",
    "let b = [1]; «some(|| b.get(0), || { b.clear(); b.push(2) }, |r| print(r))»",
    "let b = [1]; «again(|| b.get(0), || { b.clear(); b.push(2) }, |r| print(r))»",
    "let b = [1]; let h = || { b.clear(); b.push(2); b.get(0) }; «again(h, || { h(); () }, |r| print(r))»",
    "let b = [1]; let l: Vec<&u64> = []; «stores(|| b.get(0), || { b.clear(); b.push(2) }, &l)»; print(l[0])",
    "let b = [1]; let h = || { b.clear(); b.push(2) }; «across(&b, h, h)»",
    "let b = [1]; let c = [5]; «across(&b, || c.push(1), || { b.clear(); b.push(2) })»",
    "let b = [1]; «task(|| print(b[0]), || { b.clear(); b.push(2) })»",
    "let b = [1]; «task(|| { b.clear(); b.push(2) }, || print(b[0]))»",
    "let b = [1]; let h = || { b.clear(); b.push(2) }; «task(h, h)»",
    "let w = [1]; let s = [&w]; let t = [&s]; let a = w.get(0); «clears(&t)»; print(a)",
    "let w = [1]; let s = [&w]; let t = [&s]; let q = [&t]; let a = w.get(0); «clears4(&q)»; print(a)",
    "let w = [1]; «deep(&w)»",
    "let b = Buf { items: [1] }; let c = || eat(b); «both(c, c)»",
    "let b = Buf { items: [1] }; let c = || eat(b); «both(|| c(), || c())»",
    "let b = Buf { items: [1] }; let c = || eat(b); let d = wrap(c); «both(c, d)»",
    "let b = Buf { items: [1] }; «twice(|| eat(b))»",
    "let b = Buf { items: [1] }; «twice2(|| eat(b))»",
    "let b = Buf { items: [1] }; «twice3(|| eat(b))»",
    "let x = [3]; let e = &x[0]; «slot(&x, |s| s[0].clear())»; print(e)",
    "let x = [3]; let e = &x[0]; «up(&x, |s| s[0].clear())»; print(e)",
    "let b = [1]; let r = &b[0]; «both(|| b.push(2), || b.clear())»; print(r)",
];

/// The `main` of programs that have no fault.
const CLEAN: [&str; 15] = [
    "let b = [1]; let c = [5]; «reads(&b, || c.push(b[0]))»",
    "let b = [1]; let c = [5]; «held(|| b.get(0), || { c.clear(); c.push(2) }, |r| print(r))»",
    "let b = [1]; «held(|| b.len(), || { b.clear(); b.push(2) }, |r| print(r))»",
    "let b = [1]; let c = [5]; «again(|| b.get(0), || c.push(2), |r| print(r))»",
    "let b = [1]; let c = [5]; let l: Vec<&u64> = []; «stores(|| b.get(0), || c.push(2), &l)»; print(l[0])",
    "let b = [1]; let c = [5]; «across(&b, || b.push(1), || c.push(2))»",
    "let b = [1]; let c = [5]; «task(|| print(b[0]), || c.push(2))»",
    "let b = [1]; «task(|| print(b[0]), || print(b[0]))»",
    "let w = [1]; let x = [2]; let s = [&w]; let t = [&s]; let a = x.get(0); «clears(&t)»; print(a)",
    "let b = Buf { items: [1] }; let c = || eat(b); «both(c, || print(1))»",
    "let b = Buf { items: [1] }; let c = Buf { items: [1] }; «both(|| eat(b), || eat(c))»",
    "«twice(|| print(1))»",
    "«twice2(|| print(1))»",
    "let x = [3]; let e = &x[0]; «slot(&x, |s| print(s[0].len()))»; print(e)",
    "let b = [1]; «both(|| b.push(2), || b.clear())»; print(b.len())",
];

/// The name, the type parameters, the parameters and the body of a unit.
type Unit<'a> = (&'a str, &'a str, &'a str, &'a str);

/// The parts of the unit of `line`.
fn parts(line: &str) -> Option<Unit<'_>> {
    let rest = line.strip_prefix("unit ")?;
    let (head, body) = rest.split_once(") { ")?;
    let body = body.strip_suffix(" }")?;
    let (name, params) = head.split_once('(')?;
    let (name, generics) = name.find('<').map_or((name, ""), |k| name.split_at(k));
    Some((name, generics, params, body))
}

/// The units that `main` calls, also through other units. The body of a unit can
/// have an error of its own, so the program has no other unit.
fn needed(main: &str) -> Vec<Unit<'static>> {
    let all: Vec<Unit<'static>> = UNITS.lines().filter_map(parts).collect();
    let mut texts = vec![main.to_string()];
    let mut out: Vec<Unit<'static>> = Vec::new();
    while let Some(t) = texts.pop() {
        for u in &all {
            if t.contains(&format!("«{}(", u.0)) && !out.contains(u) {
                out.push(*u);
                texts.push(u.3.to_string());
            }
        }
    }
    out
}

/// The names of the parameters `params`.
fn names(params: &str) -> String {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (k, c) in params.char_indices() {
        match c {
            '(' | '<' => depth += 1,
            ')' => depth -= 1,
            '>' if !params.get(..k).is_some_and(|p| p.ends_with('-')) => depth -= 1,
            ':' if depth == 0 => {
                out.extend(params.get(start..k).map(|n| n.trim().to_string()));
            }
            ',' if depth == 0 => start = k + 1,
            _ => {}
        }
    }
    out.join(", ")
}

/// `text` with the calls of units as `makers` says: a unit of `makers` gives a
/// closure back, and the call runs it.
fn calls(rng: &mut Rng, text: &str, makers: &[&str]) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, more)) = rest.split_once('«') {
        let (call, after) = more.split_once('»').expect("the end of the call");
        out.push_str(before);
        let made = makers
            .iter()
            .any(|m| call.strip_prefix(m).is_some_and(|x| x.starts_with('(')));
        let form = if made {
            rng.pick(&[
                "call(@)",
                "{ let z = @; z() }",
                "{ let z = @; call(z) }",
                "{ let z = wrap(@); z() }",
                "{ let z = || call(@); z() }",
                "call(|| { let z = @; z() })",
            ])
        } else {
            rng.pick(&["@", "@", "@", "call(|| @)"])
        };
        // A call through a value of the function.
        let (name, args) = call.split_once('(').expect("the arguments");
        let generic = UNITS.contains(&format!("unit {name}<"));
        if !generic && rng.chance(15) {
            out.push_str("{ let v = ");
            out.push_str(name);
            out.push_str("; ");
            out.push_str(&form.replace('@', &format!("v({args}")));
            out.push_str(" }");
        } else {
            out.push_str(&form.replace('@', call));
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let (kind, main) = if rng.chance(75) {
        ("a fault", rng.pick(&FAULTY))
    } else {
        ("clean", rng.pick(&CLEAN))
    };
    let base = rng.chance(4);
    let units = needed(main);
    let makers: Vec<&str> = units
        .iter()
        .map(|u| u.0)
        .filter(|_| !base && rng.chance(65))
        .collect();
    if base {
        let plain = |t: &str| t.replace(['«', '»'], "");
        let mut text = HEAD.to_string();
        for (name, generics, params, body) in units {
            let _ = writeln!(text, "fn {name}{generics}({params}) {{ {} }}", plain(body));
        }
        let _ = writeln!(text, "fn main() {{ {} }}", plain(main));
        return (text, format!("{kind} base"));
    }
    let mut text = HEAD.to_string();
    for (name, generics, params, body) in units {
        let body = calls(&mut rng, body, &makers);
        let form = rng.below(4);
        let def = if !makers.contains(&name) {
            format!("fn {name}{generics}({params}) {{ {body} }}\n")
        } else if form == 0 {
            // The unit stays, and a second function makes a closure with it.
            let args = names(params);
            format!(
                "fn {name}_0{generics}({params}) {{ {body} }}\n\
                 fn {name}{generics}({params}) -> fn() {{ || {{ {name}_0({args}) }} }}\n"
            )
        } else if form == 1 {
            format!("fn {name}{generics}({params}) -> fn() {{ let z = || {{ {body} }}; z }}\n")
        } else {
            format!("fn {name}{generics}({params}) -> fn() {{ || {{ {body} }} }}\n")
        };
        text.push_str(&def);
    }
    let main = calls(&mut rng, main, &makers);
    let _ = writeln!(text, "fn main() {{ {main} }}");
    (text, kind.to_string())
}

#[test]
fn a_made_body_keeps_its_fault() {
    let results = outcomes("MADE_BODIES", 3000, program);
    assert_faults("MADE_BODIES", &results);
    // The checker finds each base program that has a fault, and it accepts
    // each base program that has none. A call with an argument that another
    // argument changes is W0312 in each case.
    let wrong: Vec<u64> = results
        .iter()
        .filter(|(c, o)| {
            (c.kind == "a fault base" && !o.rejected)
                || (c.kind == "clean base" && o.rejected && !o.text.contains("W0312"))
        })
        .map(|(c, _)| c.seed)
        .collect();
    assert!(wrong.is_empty(), "wrong: {wrong:?}");
}
