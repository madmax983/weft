//! A generic function that gets two results from callbacks, and a result of
//! one that frees what the other one reads (hole hunt round 86).
//!
//! The function has a result of `f` in a variable, a list, an enum, a struct
//! or a closure. It then gives a result of `m` to `n`, or `n` runs it. With the
//! right type arguments this frees the list that the result of `f` reads.
//!
//! The test makes each combination of the tables, for the generic function
//! and for its copy for the types. `TWO_RESULTS_FROM` and `TWO_RESULTS_COUNT`
//! select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes};

/// The body of the function.
const BODIES: [&str; 61] = [
    "let a = f(); n(m()); h(a)",
    "let a = f(); let b = m(); n(b); h(a)",
    "let b = m(); let a = f(); n(b); h(a)",
    "let a = f(); let b = m(); h(a); n(b)",
    "let a = [f()]; n(m()); match a.pop() { Some(x) => h(x), None => () }",
    "let v = Vec.new(); v.push(f()); let w = Vec.new(); w.push(m()); match w.pop() { Some(x) => n(x), None => () }; match v.pop() { Some(x) => h(x), None => () }",
    "let p = (f(), m()); let (a, b) = p; n(b); h(a)",
    "with(f(), m(), n, h)",
    "let a = f(); run(m(), n); h(a)",
    "let a = f(); let k = || n(m()); k(); h(a)",
    "let a = f(); let b = m(); let k = || n(b); k(); h(a)",
    "let k = || h(f()); n(m()); k()",
    "let a = f(); let k = || h(a); n(m()); k()",
    "let s = P { a: f(), b: m() }; n(s.b); h(s.a)",
    "let a = f(); handle O { fn o() { n(m()); resume(()) } } in { O.o() }; h(a)",
    "let a = f(); handle O { fn o() { n(m()); resume(()) } } in { O.o(); h(a) }",
    "let a = None; for i in 0..2 { match a { Some(x) => h(x), None => () }; a = Some(f()); n(m()) }",
    "let q = || f(); let a = q(); n(m()); h(a)",
    "let q = || m(); let a = f(); n(q()); h(a)",
    "let k = keep(f()); n(m()); h(k())",
    "let a = id(f()); n(id2(m())); h(a)",
    "run(m(), |y| { let a = f(); n(y); h(a) })",
    "let a = f(); scope { s => s.spawn(|| h(a)); n(m()) }",
    "let a = f(); let b = m(); let _ = fork(|| h(a), || n(b))",
    "let x = Some(m()); let a = f(); match x { Some(b) => n(b), None => () }; h(a)",
    "let v = [f()]; let w = [m()]; match pp(&w) { Some(x) => n(x), None => () }; match pp(&v) { Some(x) => h(x), None => () }",
    "let a = f(); let s = P2 { w: [m()] }; match s.w.pop() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let w = [[m()]]; match w.pop() { Some(q) => match q.pop() { Some(x) => n(x), None => () }, None => () }; h(a)",
    "let a = f(); let w = Vec.new(); put(&w, m()); match w.pop() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let w = Vec.new(); let k = || w.push(m()); k(); match w.pop() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let w = Vec.new(); let k = |z: U| w.push(z); k(m()); match w.pop() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let w = [m()]; let k = || w.pop(); match k() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let w = [m()]; let k = || match w.pop() { Some(x) => n(x), None => () }; k(); h(a)",
    "let a = f(); let w = [m()]; handle O { fn o() { match w.pop() { Some(x) => n(x), None => () }; resume(()) } } in { O.o() }; h(a)",
    "let a = f(); scope { s => { let t = s.spawn(|| m()); let b = t.join(); n(b) } }; h(a)",
    "let a = f(); let (b, z) = fork(|| m(), || 1); n(b); h(a)",
    "let a = f(); let r = Rc.new(P2 { w: [m()] }); match r.w.pop() { Some(x) => n(x), None => () }; h(a)",
    "let v = [f()]; let w = [m()]; sw(&w, &w); match w.pop() { Some(x) => n(x), None => () }; match v.pop() { Some(x) => h(x), None => () }",
    "let a = f(); let b = handle Q { fn q() { resume(1) } } in { Q.q(); m() }; n(b); h(a)",
    "let a = f(); let w = mkl(m()); match w.pop() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let w = L2 { x: m(), t: None }; n(w.x); h(a)",
    "let a = f(); let b = two(m, 1); n(b); h(a)",
    "let a = f(); let b = two(|| m(), 1); n(b); h(a)",
    "let a = f(); let b = m(); let k = || { let z = b; n(z) }; k(); h(a)",
    "let a = f(); let b = m(); let k = || n(id2(b)); k(); h(a)",
    "let a = f(); let b = Some(m()); let k = || match b { Some(x) => n(x), None => () }; k(); h(a)",
    "let a = f(); let b = [m()]; let k = || match b.pop() { Some(x) => n(x), None => () }; k(); h(a)",
    "let a = f(); let b = [m()]; let k = |q: &Vec<U>| match q.pop() { Some(x) => n(x), None => () }; k(&b); h(a)",
    "let a = f(); let b = m(); let k = |q: U| { let w = [q]; match w.pop() { Some(x) => n(x), None => () } }; k(b); h(a)",
    "let a = f(); let b = [m()]; let k = || b.pop(); match k() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = [m()]; let k = |q: &Vec<U>| q.pop(); match k(&b) { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = m(); let k = |q: U| { let w = [q]; w.pop() }; match k(b) { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = m(); let k = || { let w = [b]; w.pop() }; match k() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = [m()]; let j = || b.pop(); let k = || j(); match k() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = [m()]; let j = || || b.pop(); let k = j(); match k() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = [m()]; let k = || n(m()); k(); h(a)",
    "let a = f(); let k = || { let w = [m()]; match w.pop() { Some(x) => n(x), None => () } }; k(); h(a)",
    "let a = f(); let b = [m()]; handle O { fn o() { match b.pop() { Some(x) => n(x), None => () }; resume(()) } } in { O.o() }; h(a)",
    "let a = f(); let b = [m()]; let c = Vec.new(); let k = || { match b.pop() { Some(x) => c.push(x), None => () } }; k(); match c.pop() { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = [m()]; let c = None; let k = || { c = b.pop() }; k(); match c { Some(x) => n(x), None => () }; h(a)",
    "let a = f(); let b = [m()]; let c = m(); let k = || { c = m() }; k(); n(c); h(a)",
];

/// The type of the result of `f`, the value of `f`, and the value of `h`.
const READS: [(&str, &str, &str); 4] = [
    ("&u64", "|| &v[0]", "|x| print(x)"),
    (
        "fn() -> u64",
        "|| { let r = &v[0]; || r + 0 }",
        "|x| print(x())",
    ),
    (
        "Option<&u64>",
        "|| Some(&v[0])",
        "|x| match x { Some(y) => print(y), None => () }",
    ),
    ("fn()", "|| { let r = &v[0]; || print(r) }", "|x| x()"),
];

/// The type of the result of `m`, the value of `m`, and the value of `n`.
const FREES: [(&str, &str, &str); 7] = [
    ("fn()", "|| || v.push(4)", "|y| y()"),
    ("&Vec<u64>", "|| &v", "|y| y.push(4)"),
    ("u64", "|| 4", "|y| v.push(y)"),
    ("fn(u64)", "|| |z| v.push(z)", "|y| y(1)"),
    (
        "Option<fn()>",
        "|| Some(|| v.push(4))",
        "|y| match y { Some(k) => k(), None => () }",
    ),
    ("fn()", "|| || print(1)", "|y| y()"),
    ("&Vec<u64>", "|| &v", "|y| print(y.len())"),
];

/// The values of [`FREES`] that do not change the list.
const KEEPS: [usize; 2] = [5, 6];

/// How the program calls the function.
const CALLS: [&str; 4] = [
    "go(ARGS)",
    "go2(ARGS)",
    "{ let k = go; k(ARGS) }",
    "ap(go, ARGS)",
];

/// The names `T` and `U` in `text` become the types `t` and `u`.
fn with_types(text: &str, t: &str, u: &str) -> String {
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
        out.push_str(match w {
            "T" => t,
            "U" => u,
            w => w,
        });
        rest = r;
    }
    out
}

/// The function and the functions that it calls, for the types `T` and `U`.
/// `p` has the type parameters of `go`: `<T, U>`, or nothing for the copy.
fn items(body: &str, row: &str, p: [&str; 3]) -> String {
    let [both, one, two] = p;
    // A struct of the copy can have an error of its own (a field with a
    // reference): only the programs that use it have it.
    let structs = [
        ("P {", format!("struct P{both} {{ a: T, b: U }}\n")),
        ("P2 {", format!("struct P2{two} {{ w: Vec<U> }}\n")),
        (
            "L2 {",
            format!("struct L2{two} {{ x: U, t: Option<u64> }}\n"),
        ),
    ];
    let structs: String = structs
        .into_iter()
        .filter_map(|(name, text)| body.contains(name).then_some(text))
        .collect();
    format!(
        "{structs}fn id{one}(x: T) -> T {{ x }}
fn id2{two}(x: U) -> U {{ x }}
fn keep{one}(x: T) -> fn() -> T {{ || x }}
fn run{two}(x: U, n: fn(U)) {{ n(x) }}
fn with{both}(a: T, b: U, n: fn(U), h: fn(T)) {{ n(b); h(a) }}
fn put{two}(w: &Vec<U>, x: U) {{ w.push(x) }}
fn mkl{two}(x: U) -> Vec<U> {{ [x] }}
fn two{two}(m: fn() -> U, i: u64) -> U {{ if i == 0 {{ m() }} else {{ m() }} }}
fn go{both}(f: fn() -> T, h: fn(T), m: fn() -> U, n: fn(U)){row} {{ {body} }}
fn go2{both}(f: fn() -> T, h: fn(T), m: fn() -> U, n: fn(U)){row} {{ go(f, h, m, n) }}
fn ap{both}(k: fn(fn() -> T, fn(T), fn() -> U, fn(U)){row}, f: fn() -> T, h: fn(T), m: fn() -> U, n: fn(U)){row} {{ k(f, h, m, n) }}"
    )
}

/// The index of the value of [`FREES`] in program `n`.
fn frees(n: u64) -> usize {
    usize::try_from(n).unwrap() % FREES.len()
}

/// The text and the kind of program `n`.
fn program(n: u64) -> (String, String) {
    let n = usize::try_from(n).unwrap();
    let (u, m, give) = FREES[n % FREES.len()];
    let k = n / FREES.len();
    let (t, f, h) = READS[k % READS.len()];
    let k = k / READS.len();
    let body = BODIES[k % BODIES.len()];
    let generic = k / BODIES.len() == 0;
    // Each call of the function with each pair of types, in some bodies.
    let call = CALLS[(k + n) % CALLS.len()];
    let row = if body.contains("scope") {
        " / async"
    } else if body.contains("fork") {
        " / par"
    } else {
        ""
    };
    let items = if generic {
        items(body, row, ["<T, U>", "<T>", "<U>"])
    } else {
        with_types(&items(body, row, [""; 3]), t, u)
    };
    let call = call.replace("ARGS", &format!("{f}, {h}, {m}, {give}"));
    let src = format!(
        "effect O {{ fn o() }}
effect Q {{ fn q() -> u64 }}
fn pp<V>(w: &Vec<V>) -> Option<V> {{ w.pop() }}
fn sw<V>(a: &Vec<V>, b: &Vec<V>) {{ match a.pop() {{ Some(x) => b.push(x), None => () }} }}
{items}
fn main(){row} {{
 let v = [1, 2, 3]
 {call}
}}
"
    );
    let kind = if generic { "generic" } else { "copy" };
    (src, format!("{kind} {body} | {t} | {u}"))
}

#[test]
fn a_result_that_frees_what_another_result_reads() {
    let all = BODIES.len() * READS.len() * FREES.len() * 2;
    let results = outcomes("TWO_RESULTS", u64::try_from(all).unwrap(), program);
    assert_faults("TWO_RESULTS", &results);
    if results.len() == all {
        // The function itself is good: the program is clean if `n` changes
        // nothing.
        let clean = results.iter().filter(|(c, o)| {
            c.kind.starts_with("generic") && KEEPS.contains(&frees(c.seed)) && !o.rejected
        });
        let clean = clean.count();
        assert!(clean >= 300, "{clean}");
    }
}
