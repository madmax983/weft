//! A closure with a reference in its environment, in a struct, an enum, a list
//! or another holder (hole hunt round 87).
//!
//! In the first test a callee gets the holder, by value or by reference. Code of
//! the call changes the place of the reference (a callback, a result of a
//! callback, the clause of a handler, a task), and then the callee runs the
//! closure. In the second test a struct, an enum or a list with a type parameter
//! holds a result of a callback, and a second callback frees what it reads.
//!
//! `HELD_CLOSURES_FROM`, `HELD_CLOSURES_COUNT`, `HELD_RESULTS_FROM` and
//! `HELD_RESULTS_COUNT` select some of the programs.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes};

/// The type of the holder, its value (`MADE` is the closure), and the code that
/// runs the closure of the holder `s`.
const HOLDERS: [(&str, &str, &str); 13] = [
    ("fn()", "MADE", "run(s)"),
    ("H", "H { f: MADE }", "run(s.f)"),
    ("N", "N { h: H { f: MADE }, n: 1 }", "run(s.h.f)"),
    ("L", "L { fs: [MADE] }", "run(s.fs[0])"),
    ("E", "A(MADE)", "match s { A(x) => run(x), B => () }"),
    ("Vec<fn()>", "[MADE]", "run(s[0])"),
    ("Vec<H>", "[H { f: MADE }]", "run(s[0].f)"),
    ("Vec<Vec<fn()>>", "[[MADE]]", "run(s[0][0])"),
    (
        "Option<fn()>",
        "Some(MADE)",
        "match s { Some(x) => run(x), None => () }",
    ),
    ("(fn(), u64)", "(MADE, 1)", "run(s.0)"),
    ("Box<H>", "Box.new(H { f: MADE })", "run(s.f)"),
    ("Rc<H>", "Rc.new(H { f: MADE })", "run(s.f)"),
    (
        "Vec<Option<fn()>>",
        "[Some(MADE)]",
        "match s[0] { Some(x) => run(x), None => () }",
    ),
];

/// A callee: its second parameter, its body (`USE` runs the closure), the
/// argument, the code around the call, and the row.
const CALLEES: [[&str; 5]; 11] = [
    ["g: fn()", "g(); USE", "|| v.push(4)", "CALL", ""],
    ["w: &Vec<u64>", "w.push(4); USE", "&v", "CALL", ""],
    [
        "g: fn()",
        "let k = || g(); k(); USE",
        "|| v.push(4)",
        "CALL",
        "",
    ],
    ["g: fn()", "run(g); USE", "|| v.push(4)", "CALL", ""],
    [
        "n: u64",
        "O.o(); USE",
        "1",
        "handle O { fn o() { v.push(4); resume(()) } } in { CALL }",
        " / O",
    ],
    [
        "gs: &Vec<fn()>",
        "run(gs[0]); USE",
        "&[|| v.push(4)]",
        "CALL",
        "",
    ],
    [
        "g: fn() -> &Vec<u64>",
        "g().push(4); USE",
        "|| &v",
        "CALL",
        "",
    ],
    [
        "g: fn(u64) -> fn()",
        "let k = g(1); k(); USE",
        "|n: u64| || v.push(n)",
        "CALL",
        "",
    ],
    [
        "g: fn()",
        "scope { t => t.spawn(g); () }; USE",
        "|| v.push(4)",
        "CALL",
        " / async",
    ],
    ["g: fn()", "USE; g()", "|| v.push(4)", "CALL", ""],
    ["g: fn()", "g(); USE", "|| print(1)", "CALL", ""],
];

/// The callees that change nothing before the closure runs.
const KEEPS: [usize; 2] = [9, 10];

/// How the program calls the callee `c` of a holder `S` and an argument `Z`.
const CALLS: [&str; 5] = [
    "c(S, Z)",
    "{ let k = c; k(S, Z) }",
    "{ let k = |s: TS, z: TZ| c(s, z); k(S, Z) }",
    "{ let k = || c(S, Z); k() }",
    "ap(c, S, Z)",
];

/// The functions that make the closure. The closure of `mkr` holds a reference
/// to an element; the closure of `mkw` reads the list again.
const MAKERS: [&str; 2] = ["mkr", "mkw"];

/// Takes the index of a table with `len` rows from `n`.
const fn take(n: &mut usize, len: usize) -> usize {
    let i = *n % len;
    *n /= len;
    i
}

/// Replaces each word of `text` that `new` gives a text for.
fn words<'a>(text: &'a str, new: impl Fn(&'a str) -> Option<&'a str>) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let n = if word(c) {
            rest.find(|c| !word(c)).unwrap_or(rest.len())
        } else {
            c.len_utf8()
        };
        let (w, r) = rest.split_at(n);
        out.push_str(new(w).unwrap_or(w));
        rest = r;
    }
    out
}

/// The text and the kind of program `n` of the first test.
fn held_closure(n: u64) -> (String, String) {
    let mut n = usize::try_from(n).unwrap();
    let maker = MAKERS[take(&mut n, MAKERS.len())];
    let call = CALLS[take(&mut n, CALLS.len())];
    let [param, body, arg, around, row] = CALLEES[take(&mut n, CALLEES.len())];
    let by_ref = take(&mut n, 2) == 1;
    let (ty, value, run) = HOLDERS[take(&mut n, HOLDERS.len())];
    let ty = if by_ref {
        format!("&{ty}")
    } else {
        ty.to_owned()
    };
    let (_, arg_ty) = param.split_once(": ").unwrap();
    let held = if by_ref { "&b" } else { "b" };
    let call = words(call, |w| match w {
        "S" => Some(held),
        "Z" => Some(arg),
        "TS" => Some(&ty),
        "TZ" => Some(arg_ty),
        _ => None,
    });
    let call = around.replace("CALL", &call);
    let body = body.replace("USE", run);
    let value = value.replace("MADE", &format!("{maker}(&v)"));
    let main_row = if row.contains("async") { row } else { "" };
    let src = format!(
        "struct H {{ f: fn() }}
struct N {{ h: H, n: u64 }}
struct L {{ fs: Vec<fn()> }}
enum E {{ A(fn()), B }}
effect O {{ fn o() }}
fn mkr(w: &Vec<u64>) -> fn() {{ let r = &w[0]; || print(r) }}
fn mkw(w: &Vec<u64>) -> fn() {{ || print(w[0]) }}
fn run(q: fn()) {{ q() }}
fn c(s: {ty}, {param}){row} {{ {body} }}
fn ap(k: fn({ty}, {arg_ty}){row}, s: {ty}, z: {arg_ty}){row} {{ k(s, z) }}
fn main(){main_row} {{
 let v = [1, 2]
 let b = {value}
 {call}
}}
"
    );
    (src, format!("{maker} {ty} | {body}"))
}

#[test]
fn a_closure_in_a_holder_that_a_callee_runs() {
    let all = HOLDERS.len() * 2 * CALLEES.len() * CALLS.len() * MAKERS.len();
    let results = outcomes("HELD_CLOSURES", u64::try_from(all).unwrap(), held_closure);
    assert_faults("HELD_CLOSURES", &results);
    if results.len() == all {
        // The callees that change nothing first, and the closures that read the
        // list again behind a reference to the holder.
        let clean = results.iter().filter(|(c, o)| {
            let n = usize::try_from(c.seed).unwrap();
            let callee = n / MAKERS.len() / CALLS.len() % CALLEES.len();
            KEEPS.contains(&callee) && !o.rejected
        });
        let clean = clean.count();
        assert!(clean >= 320, "{clean}");
        let again = results
            .iter()
            .filter(|(c, o)| c.kind.starts_with("mkw &") && !o.rejected);
        let again = again.count();
        assert!(again >= 650, "{again}");
    }
}

/// A struct with a type parameter that holds one value.
const BAG: &str = "struct Out<T> { bag: Bag<T> }
struct Bag<T> { it: T }
impl<T> Bag<T> {
 fn give(self: Bag<T>, h: fn(T)) { h(self.it) }
 fn both(self: Bag<T>, g: fn(), h: fn(T)) { let a = self.it; g(); h(a) }
 fn set(self: &Bag<T>, x: T) { self.it = x }
 fn setg(self: &Bag<T>, x: T, g: fn()) { self.it = x; g() }
 fn run(self: Bag<T>, k: fn(T)) { k(self.it) }
 fn look(self: &Bag<T>, k: fn(&T)) { k(&self.it) }
 fn later(self: Bag<T>, h: fn(T)) -> fn() { let a = self.it; || h(a) }
 fn turn(self: Bag<T>, g: fn()) -> Bag<T> { g(); self }
 fn make(f: fn() -> T, g: fn(), h: fn(T)) { let b = Bag { it: f() }; g(); h(b.it) }
 fn make2(f: fn() -> T, g: fn(), h: fn(T)) { let b = Bag { it: f() }; b.both(g, h) }
}
fn mkbag<T>(f: fn() -> T) -> Bag<T> { Bag { it: f() } }
";

/// A list in a struct.
const LOT: &str = "struct Lot<T> { xs: Vec<T> }
impl<T> Lot<T> {
 fn add(self: &Lot<T>, x: T) { self.xs.push(x) }
 fn addg(self: &Lot<T>, x: T, g: fn()) { self.xs.push(x); g() }
 fn take(self: &Lot<T>) -> Option<T> { self.xs.pop() }
 fn each(self: &Lot<T>, g: fn(), h: fn(T)) { while self.xs.len() > 0 { match self.xs.pop() { Some(x) => { g(); h(x) }, None => () } } }
 fn drain(self: &Lot<T>, k: fn(T)) { while self.xs.len() > 0 { match self.xs.pop() { Some(x) => k(x), None => () } } }
}
";

/// An enum.
const ONE: &str = "enum One<T> { A(T), B }
impl<T> One<T> {
 fn open(self: One<T>, h: fn(T)) { match self { A(x) => h(x), B => () } }
 fn openg(self: One<T>, g: fn(), h: fn(T)) { match self { A(x) => { g(); h(x) }, B => () } }
}
";

/// The body of the function: `f` gives the value, `g` changes the place, and
/// `h` reads the value.
const BODIES: [&str; 30] = [
    "let b = Bag { it: f() }; g(); b.give(h)",
    "let b = Bag { it: f() }; b.both(g, h)",
    "let b = Bag { it: f() }; let a = b.it; g(); h(a)",
    "let b = mkbag(f); g(); b.give(h)",
    "Bag.make(f, g, h)",
    "Bag.make2(f, g, h)",
    "let b = Bag { it: f() }; b.it = f(); g(); h(b.it)",
    "let b = Bag { it: f() }; b.set(f()); g(); b.give(h)",
    "let b = Bag { it: f() }; b.setg(f(), g); b.give(h)",
    "let b = Bag { it: f() }; let k = || b.give(h); g(); k()",
    "let b = Bag { it: f() }; let k = || g(); k(); b.give(h)",
    "let b = [Bag { it: f() }]; g(); match b.pop() { Some(x) => x.give(h), None => () }",
    "let b = Bag { it: f() }; let c = Out { bag: b }; g(); c.bag.give(h)",
    "let b = Bag { it: f() }; b.run(|q| { g(); h(q) })",
    "let b = Bag { it: f() }; b.look(|q| { g(); () }); b.give(h)",
    "let b = Bag { it: f() }; let k = b.later(h); g(); k()",
    "let b = Bag { it: f() }; b.turn(g).give(h)",
    "let b = Lot { xs: [f()] }; g(); match b.take() { Some(x) => h(x), None => () }",
    "let b = Lot { xs: [] }; b.add(f()); g(); match b.take() { Some(x) => h(x), None => () }",
    "let b = Lot { xs: [] }; b.addg(f(), g); match b.take() { Some(x) => h(x), None => () }",
    "let b = Lot { xs: [f()] }; b.each(g, h)",
    "let b = Lot { xs: [f(), f()] }; b.each(g, h)",
    "let b = Lot { xs: [f()] }; b.drain(|q| { h(q); g() })",
    "let b = Lot { xs: [f(), f()] }; b.drain(|q| { h(q); g() })",
    "let b = Lot { xs: [f(), f()] }; b.drain(|q| { g(); h(q) })",
    "let b = One.A(f()); g(); match b { A(x) => h(x), B => () }",
    "let b = A(f()); g(); b.open(h)",
    "let b = A(f()); b.openg(g, h)",
    "let b = B; b = A(f()); g(); b.open(h)",
    "let b = (Bag { it: f() }, 1); g(); b.0.give(h)",
];

/// The type of the result of `f`, the value of `f`, and the value of `h`.
const READS: [(&str, &str, &str); 3] = [
    ("&u64", "|| &v[0]", "|x| print(x)"),
    ("fn()", "|| { let r = &v[0]; || print(r) }", "|x| x()"),
    (
        "Option<&u64>",
        "|| Some(&v[0])",
        "|x| match x { Some(y) => print(y), None => () }",
    ),
];

/// The value of `g`. The last one changes nothing.
const FREES: [&str; 3] = ["|| v.push(4)", "|| v.clear()", "|| print(1)"];

/// How the program calls the function.
const GOES: [&str; 3] = ["go(F, G, H)", "go2(F, G, H)", "{ let k = go; k(F, G, H) }"];

/// The text and the kind of program `n` of the second test.
fn held_result(n: u64) -> (String, String) {
    let mut n = usize::try_from(n).unwrap();
    let g = FREES[take(&mut n, FREES.len())];
    let (ty, f, h) = READS[take(&mut n, READS.len())];
    let call = GOES[take(&mut n, GOES.len())];
    let generic = take(&mut n, 2) == 0;
    let body = BODIES[take(&mut n, BODIES.len())];
    let holder = if body.contains("ag") {
        BAG
    } else if body.contains("Lot") {
        LOT
    } else {
        ONE
    };
    let items = format!(
        "{holder}fn go<T>(f: fn() -> T, g: fn(), h: fn(T)) {{ {body} }}
fn go2<T>(f: fn() -> T, g: fn(), h: fn(T)) {{ go(f, g, h) }}
"
    );
    let items = if generic {
        items
    } else {
        words(&items.replace("<T>", ""), |w| (w == "T").then_some(ty))
    };
    let call = words(call, |w| match w {
        "F" => Some(f),
        "G" => Some(g),
        "H" => Some(h),
        _ => None,
    });
    let src = format!(
        "{items}fn main() {{
 let v = [1, 2, 3]
 {call}
}}
"
    );
    let kind = if generic { "generic" } else { "copy" };
    (src, format!("{kind} {ty} | {body} | {g}"))
}

#[test]
fn a_holder_of_a_result_of_a_callback() {
    let all = FREES.len() * READS.len() * GOES.len() * 2 * BODIES.len();
    let results = outcomes("HELD_RESULTS", u64::try_from(all).unwrap(), held_result);
    assert_faults("HELD_RESULTS", &results);
    if results.len() == all {
        let clean = results.iter().filter(|(c, o)| {
            c.kind.starts_with("generic")
                && usize::try_from(c.seed).unwrap() % FREES.len() == 2
                && !o.rejected
        });
        let clean = clean.count();
        assert!(clean >= 200, "{clean}");
    }
}
