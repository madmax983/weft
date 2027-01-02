//! A reference to a value that holds a closure, and the closure keeps a
//! reference in its environment (hole hunt round 88).
//!
//! `let c = &b; v.push(4); use(c)`: the type of `b` (`struct H { f: fn() }`)
//! does not name the reference into `v`. In the first test the closure comes to
//! its run through a reference, a closure, a callee, a clause or a list. In the
//! second test a generic function holds a reference to a result of a callback,
//! and a second callback frees what the result reads.
//!
//! `HELD_WAYS_FROM`, `HELD_WAYS_COUNT`, `HELD_REFS_FROM` and `HELD_REFS_COUNT`
//! select some of the programs.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes};

/// A type that holds a closure.
struct Holder {
    /// The type.
    ty: &'static str,
    /// Its items.
    items: &'static str,
    /// The value that holds the closure `CODE`.
    make: &'static str,
    /// The closure in the holder `AT`.
    take: &'static str,
    /// The holder `AT` gets the closure `CODE`.
    put: &'static str,
    /// The run of the closure in the holder `s`.
    run: &'static str,
}

/// The types that hold a closure.
const HOLDERS: [Holder; 4] = [
    Holder { ty: "H", items: "struct H { f: fn() }\n", make: "H { f: CODE }", take: "AT.f", put: "AT.f = CODE", run: "run(s.f)" },
    Holder { ty: "Vec<fn()>", items: "", make: "[CODE]", take: "AT[0]", put: "AT[0] = CODE", run: "run(s[0])" },
    Holder { ty: "D", items: "enum E { A(fn()), B }\nstruct D { e: E }\nfn getf(s: &D) -> fn() { let z = s.e; match z { A(q) => q, B => || () } }\n", make: "D { e: A(CODE) }", take: "getf(AT)", put: "AT.e = A(CODE)", run: "let z = s.e; match z { A(x) => run(x), B => () }" },
    Holder { ty: "F", items: "struct F { e: Option<fn()> }\nfn getf(s: &F) -> fn() { let z = s.e; match z { Some(q) => q, None => || () } }\n", make: "F { e: Some(CODE) }", take: "getf(AT)", put: "AT.e = Some(CODE)", run: "let z = s.e; match z { Some(x) => run(x), None => () }" },
];

/// The functions that a program can use. `RUN` runs the closure of `s`; `TAKE`,
/// `PUT` and `MAKE` are the texts of [`Holder`]; `MAKER` makes the closure.
const ITEMS: [(&str, &str); 18] = [
    ("O", "effect O { fn o() }"),
    ("P", "effect P { fn p(s: &TYPE) }"),
    ("Q", "effect Q { fn q() -> TYPE }"),
    ("use", "fn use(s: &TYPE) { RUN }"),
    ("useg", "fn useg(s: &TYPE, g: fn()) { g(); RUN }"),
    ("id", "fn id(s: TYPE) -> TYPE { s }"),
    ("idr", "fn idr(s: &TYPE) -> &TYPE in s { s }"),
    ("later", "fn later(s: &TYPE) -> fn() { || { RUN } }"),
    ("laterv", "fn laterv(s: TYPE) -> fn() { || { RUN } }"),
    ("twice", "fn twice(s: &TYPE, g: fn()) { for i in 0..2 { RUN; g() } }"),
    ("sw", "fn sw(s: &TYPE, z: &TYPE) / mut(s, z) { let x = TAKE(s); let y = TAKE(z); PUT(s, y); PUT(z, x) }"),
    ("set", "fn set(s: &TYPE, f: fn()) / mut(s) { PUT(s, f) }"),
    ("setfrom", "fn setfrom(s: &TYPE, w: &Vec<u64>) / mut(s) { PUT(s, MAKER(w)) }"),
    ("mkh", "fn mkh(w: &Vec<u64>) -> TYPE { MAKE(MAKER(w)) }"),
    ("act", "fn act(s: &TYPE) { O.o(); RUN }"),
    ("actf", "fn actf(f: fn()) { O.o(); f() }"),
    ("Out", "struct Out { h: TYPE }"),
    ("useout", "fn useout(o: &Out, g: fn()) { g(); use(&o.h) }"),
];

/// How the closure of the holder `b` comes to its run. `CHANGE` changes the list.
const WAYS: [&str; 37] = [
    "CHANGE; use(&b)",
    "let k = || use(&b); CHANGE; k()",
    "let k = || { CHANGE; use(&b) }; k()",
    "let k = later(&b); CHANGE; k()",
    "let k = laterv(b); CHANGE; k()",
    "let c = id(b); CHANGE; use(&c)",
    "let c = idr(&b); CHANGE; use(c)",
    "let c = MAKE(nothing); sw(&b, &c); CHANGE; use(&c)",
    "let c = MAKE(nothing); sw(&b, &c); CHANGE; use(&b)",
    "let c = MAKE(nothing); set(&c, MAKER(&v)); CHANGE; use(&c)",
    "let c = MAKE(nothing); setfrom(&c, &v); CHANGE; use(&c)",
    "let c = mkh(&v); CHANGE; use(&c)",
    "twice(&b, || CHANGE)",
    "let o = Out { h: b }; useout(&o, || CHANGE)",
    "let o = Out { h: b }; CHANGE; use(&o.h)",
    "handle P { fn p(s) { CHANGE; use(s); resume(()) } } in { P.p(&b) }",
    "handle P { fn p(s) { use(s); CHANGE; resume(()) } } in { P.p(&b); P.p(&b) }",
    "handle Q { fn q() { resume(mkh(&v)) } } in { let c = Q.q(); CHANGE; use(&c) }",
    "handle O { fn o() { CHANGE; resume(()) } } in { act(&b) }",
    "handle O { fn o() { CHANGE; resume(()) } } in { let k = || act(&b); k() }",
    "handle O { fn o() { CHANGE; resume(()) } } in { actf(|| use(&b)) }",
    "handle O { fn o() { CHANGE; resume(()) } } in { actf(later(&b)) }",
    "handle O { fn o() { use(&b); resume(()) } } in { CHANGE; O.o() }",
    "handle O { fn o() { use(&b); resume(()) } } in { let k = || O.o(); CHANGE; k() }",
    "useg(&b, || CHANGE)",
    "let k = || useg(&b, || CHANGE); k()",
    "let k = |g: fn()| useg(&b, g); k(|| CHANGE)",
    "let k = |s: &TYPE| { CHANGE; use(s) }; k(&b)",
    "let l = [b]; CHANGE; use(&l[0])",
    "let l = [b]; let c = l.pop(); CHANGE; match c { Some(y) => use(&y), None => () }",
    "let l = Vec.new(); l.push(mkh(&v)); CHANGE; use(&l[0])",
    "let l = [mkh(&v)]; for y in l { CHANGE; use(&y) }",
    "let k = || mkh(&v); let c = k(); CHANGE; use(&c)",
    "let m = Rc.new(Out { h: b }); CHANGE; use(&m.h)",
    "let m = Box.new(Out { h: b }); CHANGE; use(&m.h)",
    "let c = if v.len() > 1 { b } else { MAKE(nothing) }; CHANGE; use(&c)",
    "let t = (b, 1); CHANGE; use(&t.0)",
];

/// The change of the list `v`. The last one changes another list.
const CHANGES: [&str; 4] = ["v.push(4)", "grow(&v)", "run(|| v.push(4))", "u.push(4)"];

/// The functions that make the closure. The closure of `mkr` holds a reference
/// to an element; the closure of `mkw` reads the list again.
const MAKERS: [&str; 2] = ["mkr", "mkw"];

/// Takes the index of a table with `len` rows from `n`.
const fn take(n: &mut usize, len: usize) -> usize {
    let i = *n % len;
    *n /= len;
    i
}

/// Replaces `name(x)` and `name(x, y)` in `text`: `new` gets the arguments.
fn call_of(text: &str, name: &str, new: impl Fn(&[&str]) -> String) -> String {
    let mut out = String::new();
    let mut rest = text;
    let open = format!("{name}(");
    while let Some(at) = rest.find(&open) {
        let (before, after) = rest.split_at(at);
        let args = after.get(open.len()..).unwrap();
        let mut depth = 1;
        let end = args
            .char_indices()
            .find(|&(_, c)| {
                depth += i32::from(c == '(') - i32::from(c == ')');
                depth == 0
            })
            .unwrap()
            .0;
        out.push_str(before);
        out.push_str(&new(&args[..end].split(", ").collect::<Vec<_>>()));
        rest = &args[end + 1..];
    }
    out.push_str(rest);
    out
}

/// True if `text` has the word `name`.
fn has_word(text: &str, name: &str) -> bool {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|w| w == name)
}

/// The text and the kind of program `n` of the first test.
fn held_way(n: u64) -> (String, String) {
    let mut n = usize::try_from(n).unwrap();
    let maker = MAKERS[take(&mut n, MAKERS.len())];
    let change = CHANGES[take(&mut n, CHANGES.len())];
    let way = WAYS[take(&mut n, WAYS.len())];
    let h = &HOLDERS[take(&mut n, HOLDERS.len())];
    let text = |t: &str| {
        let t = call_of(t, "TAKE", |a| h.take.replace("AT", a[0]));
        let t = call_of(&t, "PUT", |a| {
            h.put.replace("AT", a[0]).replace("CODE", a[1])
        });
        let t = call_of(&t, "MAKE", |a| h.make.replace("CODE", a[0]));
        t.replace("MAKER", maker)
            .replace("RUN", h.run)
            .replace("TYPE", h.ty)
    };
    let body = text(way).replace("CHANGE", change);
    // Only the items that the program uses: a declared effect or an item with
    // an error of its own can hide a hole.
    let mut items: Vec<String> = Vec::new();
    for (name, item) in ITEMS.iter().rev() {
        let item = text(item);
        if has_word(&body, name) || items.iter().any(|i| has_word(i, name)) {
            items.push(item);
        }
    }
    items.reverse();
    let items = items.join("\n");
    let value = h.make.replace("CODE", &format!("{maker}(&v)"));
    let src = format!(
        "{}fn mkr(w: &Vec<u64>) -> fn() {{ let r = &w[0]; || print(r) }}
fn mkw(w: &Vec<u64>) -> fn() {{ || print(w[0]) }}
fn run(q: fn()) {{ q() }}
fn nothing() {{ () }}
fn grow(w: &Vec<u64>) / mut(w) {{ w.push(4) }}
{items}
fn main() {{
 let v = [1, 2]
 let u = [3]
 let b = {value}
 {body}
}}
",
        h.items
    );
    (src, format!("{maker} {} | {way} | {change}", h.ty))
}

#[test]
fn the_ways_of_a_held_closure_to_its_run() {
    let all = HOLDERS.len() * WAYS.len() * CHANGES.len() * MAKERS.len();
    let results = outcomes("HELD_WAYS", u64::try_from(all).unwrap(), held_way);
    assert_faults("HELD_WAYS", &results);
    if results.len() == all {
        // A closure that reads the list again stays good after the change.
        let clean = results
            .iter()
            .filter(|(c, o)| c.kind.starts_with("mkw") && !o.rejected);
        let clean = clean.count();
        assert!(clean >= 560, "{clean}");
    }
}

/// The functions that the generic function can use.
const HELPERS: &str = "struct Bag<T> { it: T }
fn user<T>(s: &T, h: fn(&T)) { h(s) }
fn userg<T>(s: &T, g: fn(), h: fn(&T)) { g(); h(s) }
fn idr<T>(s: &T) -> &T in s { s }
fn later<T>(s: &T, h: fn(&T)) -> fn() { || h(s) }
";

/// The body of the generic function.
const BODIES: [&str; 28] = [
    "let b = f(); let c = &b; g(); h(c)",
    "let b = f(); g(); h(&b)",
    "let b = f(); let c = &b; g(); user(c, h)",
    "let b = f(); let c = &b; let k = || h(c); g(); k()",
    "let b = f(); let c = idr(&b); g(); h(c)",
    "let b = f(); let k = later(&b, h); g(); k()",
    "let b = f(); let l = [&b]; g(); h(l[0])",
    "let l = [f()]; let c = &l[0]; g(); h(c)",
    "let l = [f()]; let c = &l; g(); h(&c[0])",
    "let b = Bag { it: f() }; let c = &b; g(); h(&c.it)",
    "let b = Bag { it: f() }; let c = &b.it; g(); h(c)",
    "let b = Some(f()); let c = &b; g(); match c { Some(x) => h(x), None => () }",
    "let b = f(); let c = &b; userg(c, g, h)",
    "let b = f(); let c = &b; handle O { fn o() { g(); resume(()) } } in { O.o(); h(c) }",
    "let b = f(); let c = &b; handle O { fn o() { g(); resume(()) } } in { O.o() }; h(c)",
    "let b = f(); let c = &b; handle O { fn o() { h(c); resume(()) } } in { g(); O.o() }",
    "let b = f(); let c = &b; for i in 0..2 { h(c); g() }",
    "let b = f(); let c = Some(&b); g(); match c { Some(x) => h(x), None => () }",
    "let b = f(); let c = (&b, 1); g(); h(c.0)",
    "let b = f(); let d = f(); let c = if 1 > 2 { &b } else { &d }; g(); h(c)",
    "let b = f(); let c = &b; b = f(); g(); h(c)",
    "let b = f(); let c = &b; g(); b = f(); h(c)",
    "let b = f(); let k = || { let c = &b; g(); h(c) }; k()",
    "let m = Rc.new(Bag { it: f() }); let c = &m.it; g(); h(c)",
    "let b = f(); let c = &b; scope { s => s.spawn(|| h(c)) }; g()",
    "let b = f(); let c = &b; g(); scope { s => s.spawn(|| h(c)); () }",
    "let b = f(); let c = &b; let _ = g(); let d = c; h(d)",
    "let b = f(); let c = &b; let j = |x: &T| h(x); g(); j(c)",
];

/// The type of the result of `f`, the value of `f`, and the value of `h`. Only
/// the generic function has the last two rows: a pattern gives the copy a `u64`
/// and no `&u64`, and there is no type `&&u64`.
const READS: [(&str, &str, &str); 5] = [
    ("H", "|| H { f: mkr(&v) }", "|x| run(x.f)"),
    ("Vec<fn()>", "|| [mkr(&v)]", "|x| run(x[0])"),
    ("H", "|| H { f: mkw(&v) }", "|x| run(x.f)"),
    ("u64", "|| v[0]", "|x| print(x)"),
    ("&u64", "|| &v[0]", "|x| print(x)"),
];

/// The value of `g`. The second one changes nothing.
const FREES: [&str; 2] = ["|| v.push(4)", "|| print(1)"];

/// How the program calls the function.
const GOES: [&str; 3] = ["go(F, G, K)", "go2(F, G, K)", "{ let k = go; k(F, G, K) }"];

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

/// The text and the kind of program `n` of the second test.
fn held_ref(n: u64) -> (String, String) {
    let mut n = usize::try_from(n).unwrap();
    let g = FREES[take(&mut n, FREES.len())];
    let call = GOES[take(&mut n, GOES.len())];
    let body = BODIES[take(&mut n, BODIES.len())];
    // The rows of `READS`, and then the same rows but the last two for the copy.
    let (generic, read) = (n < READS.len(), n % READS.len());
    let (ty, f, h) = READS[read];
    let row = if body.contains("scope") {
        " / async"
    } else {
        ""
    };
    let items = format!(
        "{HELPERS}fn go<T>(f: fn() -> T, g: fn(), h: fn(&T)){row} {{ {body} }}
fn go2<T>(f: fn() -> T, g: fn(), h: fn(&T)){row} {{ go(f, g, h) }}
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
        "K" => Some(h),
        _ => None,
    });
    let src = format!(
        "effect O {{ fn o() }}
struct H {{ f: fn() }}
fn mkr(w: &Vec<u64>) -> fn() {{ let r = &w[0]; || print(r) }}
fn mkw(w: &Vec<u64>) -> fn() {{ || print(w[0]) }}
fn run(q: fn()) {{ q() }}
{items}fn main(){row} {{
 let v = [1, 2]
 {call}
}}
"
    );
    let kind = if generic { "generic" } else { "copy" };
    (src, format!("{kind} {ty} | {body} | {g}"))
}

#[test]
fn a_reference_to_a_result_of_a_callback() {
    let all = FREES.len() * GOES.len() * BODIES.len() * (2 * READS.len() - 2);
    let results = outcomes("HELD_REFS", u64::try_from(all).unwrap(), held_ref);
    assert_faults("HELD_REFS", &results);
    if results.len() == all {
        let clean = results.iter().filter(|(c, o)| {
            c.kind.starts_with("generic")
                && usize::try_from(c.seed).unwrap() % FREES.len() == 1
                && !o.rejected
        });
        let clean = clean.count();
        assert!(clean >= 370, "{clean}");
    }
}
