//! A differential test of the checker for a function body that moves into
//! other code (hole hunt round 29).
//!
//! Each program is a small base program with marked blocks: the bodies of its
//! functions, and parts of `main`. The test puts a block into closures,
//! handlers, clauses, scopes and branches that give the value of the block
//! back. The program does the same as before, so a fault of the base program
//! stays a fault. `moved_calls.rs` does the same for calls with no value.
//!
//! `MOVED_BODIES_FROM` and `MOVED_BODIES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the callees of each program.
const HEAD: &str = "effect Log { fn log(m: i64) }
effect Wq { fn wq(k: u64) -> u64 }
effect Give { fn give() }
struct Buf { items: Vec<u64> }
struct H { f: fn() }
fn yes() -> bool { true }
fn run<T>(f: fn() -> T) -> T { f() }
fn call(f: fn()) { f() }
fn put(k: &Vec<fn()>, f: fn()) { k.push(f) }
fn holds(b: Rc<Buf>) / Log { «let r = &b.items[0]; log(1); print(r)» }
fn looks(b: &Buf) / Log { «let r = &b.items[0]; log(1); print(r)» }
fn cb(b: Rc<Buf>, h: fn()) { «let r = &b.items[0]; h(); print(r)» }
fn twice<T>(k: fn() -> T, u: fn(T)) { «let r = k(); let q = k(); u(r)» }
fn between<T>(k: fn() -> T, h: fn(), u: fn(T)) { «let r = k(); h(); u(r)» }
fn keeps<T>(k: fn() -> T, v: &Vec<T>) { «v.push(k()); v.push(k())» }
";

/// The operation of a form with a `multi` handler. A generic function of a
/// program with such an operation can run again, so only a program that needs
/// it has it.
const MULTI: &str = "effect Wm { multi fn wm(k: u64) -> u64 }\n";

/// The base programs that have a fault: the items before `main`, and the code
/// of `main`. A block is between `«` and `»`.
const FAULTY: [(&str, &str); 22] = [
    ("", "let b = Rc.new(Buf { items: [1] }); let c = b.clone(); handle Log { fn log(m) { c.items.push(2); resume(()) } } in { «holds(b.clone())» }"),
    ("", "let b = Buf { items: [1] }; handle Log { fn log(m) { b.items.push(2); resume(()) } } in { «looks(&b)» }"),
    ("fn go(b: Rc<Buf>) { «handle Log { fn log(m) { b.items.push(2); resume(()) } } in { holds(b.clone()) }» }\n", "let b = Rc.new(Buf { items: [1] }); go(b)"),
    ("fn go(b: Rc<Buf>, c: Rc<Buf>) { «cb(b, || c.items.push(2))» }\n", "let b = Rc.new(Buf { items: [1] }); go(b.clone(), b.clone())"),
    ("fn mk(a: &Vec<u64>) -> fn() { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; f» }\n", "let a = [1]; let f = «mk(&a)»; f()"),
    ("fn mk(a: &Vec<u64>) -> Option<fn()> { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; Some(f)» }\n", "let a = [1]; match «mk(&a)» { Some(f) => f(), None => () }"),
    ("fn mk(a: &Vec<u64>, k: &Vec<fn()>) { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; k.push(f)» }\n", "let a = [1]; let k: Vec<fn()> = []; mk(&a, &k); match k.pop() { Some(f) => f(), None => () }"),
    ("fn mk(a: &Vec<u64>, k: &Vec<fn()>) { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; put(k, f)» }\n", "let a = [1]; let k: Vec<fn()> = []; mk(&a, &k); match k.pop() { Some(f) => f(), None => () }"),
    ("", "let a = [1]; let f = { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; f» }; f()"),
    ("", "let a = [1]; let k: Option<fn()> = None; { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; k = Some(f)» }; match k { Some(f) => f(), None => () }"),
    ("", "let a = [1]; let k: Vec<fn()> = []; { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; k.push(f)» }; match k.pop() { Some(f) => f(), None => () }"),
    ("", "let w = [1]; «twice(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))»"),
    ("fn during<T>(k: fn() -> T, u: fn(T)) { «let r = k(); scope { s => s.spawn(k); () }; u(r)» }\n", "let w = [1]; «during(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))»"),
    ("fn both(h: fn()) / Log { «h(); log(1)» }\nfn held<T>(k: fn() -> T, u: fn(T)) / Log { «let r = k(); both(|| ()); u(r)» }\n", "let w = [1]; handle Log { fn log(m) { w.clear(); w.push(5); resume(()) } } in { «held(|| w.get(0), |r| print(r))» }"),
    ("fn waits<T>(k: fn() -> T, u: fn(T)) { «handle Wq { fn wq(zq) { let r = k(); let x = resume(1); u(r); x } } in { wq(1); k(); () }» }\n", "let w = [1]; «waits(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))»"),
    ("fn waits<T>(k: fn() -> T, u: fn(T)) { «handle Wq { fn wq(zq) { let r = k(); let x = resume(1); u(r); x } } in { wq(1); wq(2); () }» }\n", "let w = [1]; waits(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))"),
    ("fn go(w: &Vec<u64>) { «twice(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))» }\n", "let w = [1]; go(&w)"),
    ("fn go<T>(k: fn() -> T, u: fn(T)) { «twice(k, u)» }\n", "let w = [1]; go(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))"),
    ("", "let w = [1]; «between(|| w.get(0), || { w.clear(); w.push(5) }, |r| print(r))»"),
    ("", "let w: Vec<u64> = [1]; let v: Vec<&u64> = []; «keeps(|| { w.clear(); w.push(5); w.get(0) }, &v)»; print(v[0])"),
    ("fn nest(u: &Vec<u64>, f: fn(&Vec<&Vec<u64>>), h: fn(fn())) { «let slot = [u]; let r = &slot; h(|| f(r))» }\nfn go(u: &Vec<u64>, h: fn(fn())) { «nest(u, |q| q[0].push(1), h)» }\n", "let x = [3]; go(&x, |k| scope { s => s.spawn(k); s.spawn(k); () })"),
    ("fn nest(u: &Vec<u64>, f: fn(&Vec<&Vec<u64>>), h: fn(fn())) { «let slot = [u]; let r = &slot; h(|| f(r))» }\nfn go(u: &Vec<u64>) { «nest(u, |q| q[0].push(1), |k| scope { s => s.spawn(k); print(u.len()); () })» }\n", "let x = [3]; go(&x)"),
];

/// The base programs that have no fault.
const CLEAN: [(&str, &str); 14] = [
    ("", "let b = Rc.new(Buf { items: [1] }); let c = b.clone(); handle Log { fn log(m) { print(c.items.len()); resume(()) } } in { «holds(b.clone())» }"),
    ("", "let b = Buf { items: [1] }; let c = Buf { items: [1] }; handle Log { fn log(m) { c.items.push(2); resume(()) } } in { «looks(&b)» }"),
    ("fn mk(a: &Vec<u64>, w: &Vec<u64>) -> fn() { «let r = &a[0]; let f = || print(r); r = &w[0]; f» }\n", "let a = [1]; let w = [2]; let f = «mk(&a, &w)»; f()"),
    ("fn mk(a: &Vec<u64>) -> fn() { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; f(); r = &a[0]; f» }\n", "let a = [1]; let f = «mk(&a)»; f()"),
    ("fn mk(a: &Vec<u64>, k: &Vec<fn()>) { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; f(); r = &a[0]; k.push(f)» }\n", "let a = [1]; let k: Vec<fn()> = []; mk(&a, &k); match k.pop() { Some(f) => f(), None => () }"),
    ("", "let a = [1]; let k: Option<fn()> = None; «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; f(); r = &a[0]; k = Some(f)»; match k { Some(f) => f(), None => () }"),
    ("", "let a = [1]; let k: Option<fn()> = None; { «let r = &a[0]; let f = || print(r); let w = [1]; r = &w[0]; k = Some(f); f(); k = None» }; match k { Some(f) => f(), None => () }"),
    ("", "let w = [1]; «twice(|| { w.push(5); w.len() }, |r| print(r))»"),
    ("fn during<T>(k: fn() -> T, u: fn(T)) { «let r = k(); scope { s => s.spawn(k); () }; u(r)» }\n", "let w = [1]; let v = [2]; «during(|| w.get(0), |r| print(r))»"),
    ("fn both(h: fn()) / Log { «h(); log(1)» }\nfn held<T>(k: fn() -> T, u: fn(T)) / Log { «let r = k(); both(|| ()); u(r)» }\n", "let w = [1]; let v = [2]; handle Log { fn log(m) { v.push(5); resume(()) } } in { «held(|| w.get(0), |r| print(r))» }"),
    ("fn waits<T>(k: fn() -> T, u: fn(T)) { «handle Wq { fn wq(zq) { let r = k(); let x = resume(1); u(r); x } } in { wq(1); () }» }\n", "let w = [1]; «waits(|| { w.clear(); w.push(5); w.get(0) }, |r| print(r))»"),
    ("", "let w = [1]; let z = [1]; «between(|| w.get(0), || { z.clear(); z.push(5) }, |r| print(r))»"),
    ("fn nest(u: &Vec<u64>, f: fn(&Vec<&Vec<u64>>), h: fn(fn())) { «let slot = [u]; let r = &slot; h(|| f(r))» }\nfn go(u: &Vec<u64>) { «nest(u, |q| print(q[0].len()), |k| scope { s => s.spawn(k); s.spawn(k); () })» }\n", "let x = [3]; go(&x)"),
    ("fn nest(u: &Vec<u64>, f: fn(&Vec<&Vec<u64>>), h: fn(fn())) { «let slot = [u]; let r = &slot; h(|| f(r))» }\nfn go(u: &Vec<u64>) { «nest(u, |q| q[0].push(1), |k| k())» }\n", "let x = [3]; go(&x)"),
];

/// Code that runs the block `@` one time and gives its value back.
const AROUND: [&str; 14] = [
    "{ let z = || { @ }; z() }",
    "run(|| { @ })",
    "{ @ }",
    "{ let o = { @ }; o }",
    "{ let z = || { let y = || { @ }; y() }; z() }",
    "{ let z = |n: u64| { @ }; z(1) }",
    "handle Wq { fn wq(zq) { resume(1) } } in { @ }",
    "handle Wq { fn wq(zq) { resume(1) } } in { wq(1); @ }",
    "handle Wq { fn wq(zq) { @ } } in { wq(1); @ }",
    "handle Wm { fn wm(zq) { resume(1) } } in { let x = wm(1); @ }",
    "scope { t => @ }",
    "if yes() { @ } else { @ }",
    "match Some(1) { Some(n) => { @ }, None => { @ } }",
    "{ let o = Some({ @ }); match o { Some(o) => o, None => { @ } } }",
];

/// `text` with each block in 0 to 3 of the forms of [`AROUND`]. `percent` of
/// the blocks move.
fn moved(rng: &mut Rng, text: &str, percent: usize) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, more)) = rest.split_once('«') {
        let (block, after) = more.split_once('»').expect("the end of the block");
        out.push_str(before);
        // A value needs a block.
        let mut code = if before.ends_with("= ") || before.ends_with("match ") {
            format!("{{ {block} }}")
        } else {
            block.to_string()
        };
        if rng.chance(percent) {
            for _ in 0..rng.pick(&[1, 1, 1, 2, 2, 3]) {
                let form = rng.pick(&AROUND).replace('@', &code);
                if form.len() < 4000 {
                    code = form;
                }
            }
        }
        out.push_str(&code);
        rest = after;
    }
    out.push_str(rest);
    out
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let (kind, (items, main)) = if rng.chance(80) {
        ("a fault", rng.pick(&FAULTY))
    } else {
        ("clean", rng.pick(&CLEAN))
    };
    let base = rng.chance(5);
    let percent = if base { 0 } else { 60 };
    let head = moved(&mut rng, HEAD, percent / 2);
    let items = moved(&mut rng, items, percent);
    let main = moved(&mut rng, main, percent);
    let text = format!("{head}{items}fn main() {{ {main} }}\n");
    let multi = if text.contains("wm(") { MULTI } else { "" };
    let kind = if base {
        format!("{kind} base")
    } else {
        kind.to_string()
    };
    (format!("{multi}{text}"), kind)
}

#[test]
fn a_moved_body_keeps_its_fault() {
    let results = outcomes("MOVED_BODIES", 3000, program);
    assert_faults("MOVED_BODIES", &results);
    // The checker finds each base program that has a fault, and it accepts
    // each base program that has none.
    let wrong: Vec<u64> = results
        .iter()
        .filter(|(c, o)| {
            (c.kind == "a fault base" && !o.rejected) || (c.kind == "clean base" && o.rejected)
        })
        .map(|(c, _)| c.seed)
        .collect();
    assert!(wrong.is_empty(), "wrong: {wrong:?}");
}
