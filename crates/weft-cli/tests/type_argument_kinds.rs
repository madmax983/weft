//! What a generic function does with a value of a type parameter, and the
//! kind of the type argument (hole hunt round 84, issue #54).
//!
//! - A body makes a value with `f`, and holds it while it runs `g`. The value
//!   is linear or `!Move`, and `g` fails or resumes two times.
//! - A body moves the value or keeps it in its place: the errors of the call
//!   with a `!Move` type are the errors of the same function with the type in
//!   place of the parameter.
//! - A body forks with the value, and the type argument holds an `Rc`.
//!
//! The tests make each combination of the tables. `HELD_KINDS_FROM` and
//! `HELD_KINDS_COUNT` (also `MOVED_KINDS_..` and `FORKED_KINDS_..`) select some
//! of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes};

/// The items of each program of [`held`].
const HEAD: &str = "linear struct File { n: u64 }
struct Frame: !Move { buf: [u8; 4], n: u64 }
effect Q { fn q() }
effect M { MULTIfn m() }
fn open() -> File { File { n: 1 } }
fn mk() -> Frame { Frame { buf: [1, 2, 3, 4], n: 1 } }
fn one() -> u64 { 1 }
fn look<T>(x: &T) { }
fn close(f: File) {
 let File(n) = f
 print(n)
}
fn bad() / fail { fail(\"x\") }
fn app(g: fn()) { g() }
fn given<T>(a: T, g: fn(), h: fn(T)) { g(); h(a) }
";

/// The body of the generic function, and true if the value can be there while
/// the body runs `g`.
const BODIES: [(&str, bool); 23] = [
    ("let a = f(); g(); h(a)", true),
    ("g(); let a = f(); h(a)", false),
    ("let a = f(); h(a); g()", false),
    ("for i in 0..2 { let a = f(); g(); h(a) }", true),
    ("for i in 0..2 { let a = f(); h(a); g() }", false),
    ("let a = (f(), 1); g(); let (b, x) = a; h(b)", true),
    (
        "let a = Some(f()); g(); match a { Some(b) => h(b), None => () }",
        true,
    ),
    ("let a = f(); let k = || g(); k(); h(a)", true),
    ("let a = f(); let k = || { g(); h(a) }; k()", true),
    ("let a = f(); let k = || h(a); g(); k()", true),
    ("let a = f(); if c { g() }; h(a)", true),
    (
        "let a = f(); handle Q { fn q() { resume(()) } } in { g() }; h(a)",
        true,
    ),
    (
        "handle Q { fn q() { g(); resume(()) } } in { let a = f(); Q.q(); h(a) }",
        true,
    ),
    (
        "let a = f(); handle Fail { fn fail(e) { () } } in { g() }; h(a)",
        true,
    ),
    ("given(f(), g, h)", true),
    ("let a = f(); app(g); h(a)", true),
    ("let a = f(); app(|| g()); h(a)", true),
    ("let a = f(); let b = f(); h(a); g(); h(b)", true),
    ("let a = f(); h(a); let b = f(); h(b)", false),
    ("g(); h(f()); g()", false),
    ("let k = || { let a = f(); g(); h(a) }; k()", true),
    ("let k = |u: fn()| { let a = f(); u(); h(a) }; k(g)", true),
    ("let a = f(); let z = [g]; let k = z[0]; k(); h(a)", true),
];

/// The value of `g`, and what it does: nothing, a failure, or an operation
/// that resumes two times.
const CALLBACKS: [(&str, char); 7] = [
    ("|| ()", '-'),
    ("|| print(3)", '-'),
    ("|| fail(\"x\")", 'f'),
    ("|| { if c { fail(\"x\") } }", 'f'),
    ("bad", 'f'),
    ("|| bad()", 'f'),
    ("|| { M.m(); () }", 'm'),
];

/// How the program calls the function.
const CALLS: [&str; 4] = [
    "go(F, G, H, c)",
    "go2(F, G, H, c)",
    "{ let w = || go(F, G, H, c); w() }",
    "{ let g = G; go(F, g, H, c) }",
];

/// The type argument: the values of `f` and `h`.
const TYPES: [(&str, &str); 3] = [
    ("open", "close"),
    ("mk", "|x| print(x.n)"),
    ("one", "|x| print(x)"),
];

/// Program `n`: the body, the callback, the call and the type.
fn held_key(n: u64) -> (usize, usize, usize, usize) {
    let n = usize::try_from(n).unwrap();
    (
        n % BODIES.len(),
        n / BODIES.len() % CALLBACKS.len(),
        n / BODIES.len() / CALLBACKS.len() % CALLS.len(),
        n / BODIES.len() / CALLBACKS.len() / CALLS.len() % TYPES.len(),
    )
}

/// The text and the kind of program `n` of the first test.
fn held(n: u64) -> (String, String) {
    let (b, g, c, t) = held_key(n);
    let (callback, acts) = CALLBACKS[g];
    let (make, end) = TYPES[t];
    let linear = t == 0;
    // A `!Move` value does not move: the body gives a reference to it.
    let param = if linear { "fn(T)" } else { "fn(&T)" };
    let by_ref = |s: &str| s.replace("h(a)", "h(&a)").replace("h(b)", "h(&b)");
    let body = if linear {
        BODIES[b].0.to_string()
    } else {
        by_ref(BODIES[b].0).replace("h(f())", "{ let a = f(); h(&a) }")
    };
    let head = if linear {
        HEAD.to_string()
    } else {
        by_ref(&HEAD.replace("h: fn(T)", "h: fn(&T)"))
    };
    let head = head.replace("MULTI", if acts == 'm' { "multi " } else { "" });
    let call = CALLS[c]
        .replace('F', make)
        .replace('G', callback)
        .replace('H', end);
    let run = match acts {
        'f' => format!("handle Fail {{ fn fail(e) {{ print(0) }} }} in {{ {call} }}"),
        'm' => format!("handle M {{ fn m() {{ resume(()); resume(()) }} }} in {{ {call} }}"),
        _ => call,
    };
    let src = format!(
        "{head}fn go<T>(f: fn() -> T, g: fn(), h: {param}, c: bool) {{ {body} }}
fn go2<T>(f: fn() -> T, g: fn(), h: {param}, c: bool) {{ go(f, g, h, c) }}
fn main() {{ let c = true
 {run} }}
"
    );
    (src, format!("{body} | {callback} | {run}"))
}

#[test]
fn a_value_that_a_generic_function_holds_while_it_runs_a_callback() {
    let all = BODIES.len() * CALLBACKS.len() * CALLS.len() * TYPES.len();
    let results = outcomes("HELD_KINDS", u64::try_from(all).unwrap(), held);
    assert_faults("HELD_KINDS", &results);
    let wrong: Vec<String> = results
        .iter()
        .filter_map(|(case, o)| {
            let (b, g, _, t) = held_key(case.seed);
            let there = BODIES[b].1;
            let must = match (t, CALLBACKS[g].1) {
                (0, 'f') if there => "W0602",
                (1, 'm') if there && !BODIES[b].0.contains("given") => "W0503",
                // The moves of a linear value next to a `multi` operation.
                (0 | 2, 'm') => return None,
                // A handler of the body can lose the value: the body does
                // not know what the callback does.
                (0, _) if BODIES[b].0.contains("fail(e)") => return None,
                _ => "",
            };
            let ok = if must.is_empty() {
                // A move of a part, or to a callee (W0604), is an error for
                // each callback. The end of the block is no use of the value,
                // but the facts do not say so (W0503).
                t == 1 || !o.rejected
            } else {
                o.text.contains(must)
            };
            (!ok).then(|| format!("g{}: {} wants `{must}`:\n{}", case.seed, case.kind, o.text))
        })
        .take(5)
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// How the value of the second test comes: the expression.
const MAKES: [&str; 8] = [
    "f()",
    "Some(f())",
    "L { a: f(), b: 1 }",
    "Box.new(f())",
    "[f()]",
    "gg(f)",
    "(f(), 1)",
    "if c { f() } else { gg(f) }",
];

/// What the body does with the value.
const USES: [&str; 24] = [
    "let x = E; show(&x)",
    "let x = E; let y = x; show(&y)",
    "show(&E)",
    "let x = Box.new(E); ()",
    "let x = [E]; ()",
    "let v = Vec.new(); v.push(E)",
    "let x = Some(E); ()",
    "let x = id(E); show(&x)",
    "let y = E; let x = id(y); show(&x)",
    "let x = E; let g = || show(&x); g()",
    "let x = E; let g = || { let z = x; show(&z) }; g()",
    "let x = E; x = E; show(&x)",
    "let x = E; scope { s => s.spawn(|| show(&x)); () }",
    "let x = E; handle Q { fn q() { resume(()) } } in { show(&x) }",
    "let x = handle Q { fn q() { resume(()) } } in { E }; show(&x)",
    "let x = handle Q { fn q() { resume(()) } } in { Q.q(); E }; show(&x)",
    "let x = scope { s => E }; show(&x)",
    "for i in 0..2 { let x = E; show(&x) }",
    "for i in 0..2 { let x = E; let y = x; show(&y) }",
    "match Some(E) { Some(x) => show(&x), None => () }",
    "let g = || E; let x = g(); show(&x)",
    "let l = L { a: E, b: 1 }; let z = l.a; show(&z)",
    "let x = { let y = E; y }; show(&x)",
    "let h = id; let x = h(E); show(&x)",
];

/// How the program calls the function.
const RUNS: [&str; 5] = [
    "go(mk, true)",
    "go(|| mk(), true)",
    "{ let k = go; k(mk, true) }",
    "ap(go)",
    "go2(mk, true)",
];

/// The text and the kind of program `n` of the second test: the even numbers
/// have the generic function, the odd ones its copy for the type.
fn moved(n: u64) -> (String, String) {
    let generic = n % 2 == 0;
    let n = usize::try_from(n / 2).unwrap();
    let make = MAKES[n % MAKES.len()];
    let body = USES[n / MAKES.len() % USES.len()].replace('E', make);
    let run = RUNS[n / MAKES.len() / USES.len() % RUNS.len()];
    let (params, ty) = if generic { ("<T>", "T") } else { ("", "Frame") };
    let src = format!(
        "struct Frame: !Move {{ buf: [u8; 4], n: u64 }}
struct L<T> {{ a: T, b: u64 }}
effect Q {{ fn q() }}
fn mk() -> Frame {{ Frame {{ buf: [1, 2, 3, 4], n: 1 }} }}
fn show<T>(x: &T) {{ }}
fn id<T>(x: T) -> T {{ x }}
fn gg{params}(f: fn() -> {ty}) -> {ty} {{ f() }}
fn go{params}(f: fn() -> {ty}, c: bool) / async {{ {body} }}
fn go2{params}(f: fn() -> {ty}, c: bool) / async {{ go(f, c) }}
fn ap(g: fn(fn() -> Frame, bool) / async) / async {{ g(mk, true) }}
fn main() / async {{ {run} }}
"
    );
    (src, format!("{body} | {run} | {generic}"))
}

#[test]
fn a_generic_function_moves_a_value_as_its_copy_for_the_type() {
    let all = MAKES.len() * USES.len() * RUNS.len() * 2;
    let results = outcomes("MOVED_KINDS", u64::try_from(all).unwrap(), moved);
    assert_faults("MOVED_KINDS", &results);
    let codes = |text: &str| {
        let mut out: Vec<String> = text
            .lines()
            .filter_map(|l| l.strip_prefix("error[")?.get(..5).map(str::to_string))
            .collect();
        out.sort();
        out.dedup();
        out
    };
    let mut pairs = 0;
    let mut errors = 0;
    for pair in results.chunks(2) {
        let [(g, a), (_, b)] = pair else { continue };
        if g.seed % 2 == 0 {
            assert_eq!(codes(&a.text), codes(&b.text), "g{}:\n{}", g.seed, g.src);
            pairs += 1;
            errors += usize::from(a.rejected);
        }
    }
    if results.len() == all {
        assert!(errors >= 250 && pairs - errors >= 300, "{pairs} {errors}");
    }
}

/// The functions `both` that fork with a value of a type parameter. The last
/// two do not fork with it.
const FORKS: [&str; 6] = [
    "fn both<T>(x: T) / par { let _ = fork(|| eat(x), || 2) }",
    "fn both0<U>(x: U) / par { let _ = fork(|| eat(x), || 2) }
fn both<T>(x: T) / par { both0(x) }",
    "fn ap0<U>(x: U, f: fn(U) / par) / par { f(x) }
fn both0<U>(x: U) / par { let _ = fork(|| eat(x), || 2) }
fn both<T>(x: T) / par { ap0(x, both0) }",
    "fn both0<U>(x: U) / par { let _ = fork(|| eat(x), || 2) }
fn both<T>(x: T) / par { both0([x]) }",
    "fn both<T>(x: T) / par { let _ = eat(x) }",
    "fn both<T>(x: T) / par { eat(x); let _ = fork(|| 1, || 2) }",
];

/// The type and the value, and true if the value is nonportable.
const VALUES: [(&str, &str, bool); 5] = [
    ("Rc<u64>", "Rc.new(1)", true),
    ("S", "S { r: Rc.new(1) }", true),
    ("Vec<Rc<u64>>", "[Rc.new(1)]", true),
    ("fn()", "mkf(Rc.new(1))", true),
    ("u64", "1", false),
];

/// How the program runs `both`.
const FORK_RUNS: [&str; 10] = [
    "both(VAL)",
    "apply(VAL, both)",
    "gapply(VAL, both)",
    "{ let k = both; k(VAL) }",
    "{ let h = H { f: both }; let k = h.f; k(VAL) }",
    "{ let k = |x: TY| both(x); k(VAL) }",
    "{ let k = mk(); k(VAL) }",
    "{ let l = [both]; let k = l[0]; k(VAL) }",
    "{ let k = if b { both } else { both }; k(VAL) }",
    "handle E { fn e(x) { let k = both; k(x); resume(()) } } in { e(VAL) }",
];

/// The text and the kind of program `n` of the third test.
fn forked(n: u64) -> (String, String) {
    let n = usize::try_from(n).unwrap();
    let forks = FORKS[n % FORKS.len()];
    let (ty, val, _) = VALUES[n / FORKS.len() % VALUES.len()];
    let run = FORK_RUNS[n / FORKS.len() / VALUES.len() % FORK_RUNS.len()]
        .replace("VAL", val)
        .replace("TY", ty);
    let src = format!(
        "struct S {{ r: Rc<u64> }}
struct H {{ f: fn({ty}) / par }}
effect E {{ fn e(x: {ty}) }}
fn mkf(r: Rc<u64>) -> fn() {{ || {{ let q = r; () }} }}
fn eat<T>(x: T) -> u64 {{ 1 }}
{forks}
fn apply(x: {ty}, f: fn({ty}) / par) / par {{ f(x) }}
fn gapply<T>(x: T, f: fn(T) / par) / par {{ f(x) }}
fn mk() -> fn({ty}) / par {{ both }}
fn main() / par {{ let b = true
 {run} }}
"
    );
    (src, format!("{forks} | {run}"))
}

#[test]
fn a_fork_branch_gets_a_value_of_a_type_argument() {
    let all = FORKS.len() * VALUES.len() * FORK_RUNS.len();
    let results = outcomes("FORKED_KINDS", u64::try_from(all).unwrap(), forked);
    assert_faults("FORKED_KINDS", &results);
    for (case, o) in &results {
        let n = usize::try_from(case.seed).unwrap();
        let must = n % FORKS.len() < 4 && VALUES[n / FORKS.len() % VALUES.len()].2;
        assert_eq!(
            o.text.contains("W0401"),
            must,
            "g{}:\n{}\n{}",
            case.seed,
            case.src,
            o.text
        );
    }
}

/// The body of the inner generic function of the fourth test, and true if
/// it holds the value at an abort for each `g`.
const INNER: [(&str, bool); 6] = [
    (
        "handle O { fn o() { () } } in { let a = f(); O.o(); h(a) }",
        true,
    ),
    (
        "handle O { fn o() { () } } in { let a = f(); g(); O.o(); h(a) }",
        true,
    ),
    ("let a = f(); g(); h(a)", false),
    (
        "handle O { fn o() { () } } in { let a = f(); g(); h(a) }",
        false,
    ),
    (
        "handle O { fn o() { () } } in { O.o(); h(f()) }; h(f())",
        false,
    ),
    (
        "handle O { fn o() { resume(()) } } in { O.o(); h(f()) }; g()",
        false,
    ),
];

/// How a generic function calls the inner one.
const MIDDLE: [&str; 10] = [
    "inner(f, g, h)",
    "let k = || inner(f, g, h); k()",
    "let k = inner; k(f, g, h)",
    "ap(inner, f, g, h)",
    "ap(|x, y, z| inner(x, y, z), f, g, h)",
    "if true { inner(f, g, h) }",
    "inner2(f, g, h)",
    "for i in 0..1 { inner(f, g, h) }",
    "handle P { fn p() { inner(f, g, h); resume(()) } } in { P.p() }",
    "let l = [inner]; let k = l[0]; k(f, g, h)",
];

/// The text and the kind of program `n` of the fourth test.
fn caught(n: u64) -> (String, String) {
    let n = usize::try_from(n).unwrap();
    let inner = INNER[n % INNER.len()].0;
    let middle = MIDDLE[n / INNER.len() % MIDDLE.len()];
    let n = n / INNER.len() / MIDDLE.len();
    let g = ["|| ()", "|| O.o()"][n % 2];
    let (make, end) = [("open", "close"), ("one", "|x| print(x)")][n / 2 % 2];
    let src = format!(
        "linear struct File {{ n: u64 }}
effect O {{ fn o() }}
effect P {{ fn p() }}
fn open() -> File {{ File {{ n: 1 }} }}
fn one() -> u64 {{ 1 }}
fn close(f: File) {{
 let File(n) = f
 print(n)
}}
fn ap<T>(k: fn(fn() -> T, fn(), fn(T)), f: fn() -> T, g: fn(), h: fn(T)) {{ k(f, g, h) }}
fn inner<T>(f: fn() -> T, g: fn(), h: fn(T)) {{ {inner} }}
fn inner2<T>(f: fn() -> T, g: fn(), h: fn(T)) {{ inner(f, g, h) }}
fn go<T>(f: fn() -> T, g: fn(), h: fn(T)) {{ {middle} }}
fn main() {{ handle O {{ fn o() {{ () }} }} in {{ go({make}, {g}, {end}) }} }}
"
    );
    (src, format!("{inner} | {middle} | {g} | {make}"))
}

#[test]
fn a_caller_of_a_caller_sees_the_abort_of_a_generic_function() {
    let all = INNER.len() * MIDDLE.len() * 2 * 2;
    let results = outcomes("CAUGHT_KINDS", u64::try_from(all).unwrap(), caught);
    assert_faults("CAUGHT_KINDS", &results);
    let count = |made: &str| {
        let of = results.iter().filter(|(c, _)| c.kind.ends_with(made));
        of.filter(|(_, o)| o.text.contains("W0602")).count()
    };
    for (case, o) in &results {
        let (inner, middle) = (
            INNER[usize::try_from(case.seed).unwrap() % INNER.len()],
            case.kind.as_str(),
        );
        // A linear value at the abort of the function itself.
        if inner.1 && middle.ends_with("open") {
            assert!(o.text.contains("W0602"), "{middle}:\n{}", o.text);
        }
    }
    assert_eq!(count("one"), 0);
    if results.len() == all {
        assert!(count("open") >= 50, "{}", count("open"));
    }
}
