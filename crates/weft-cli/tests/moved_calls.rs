//! A differential test of the checker for a call that moves into other code
//! (hole hunt round 25).
//!
//! Each program is a small base program with one marked call. The test puts
//! the call into closures, clauses, callees, lists and scopes. The program
//! does the same as before, so a fault of the base program stays a fault.
//!
//! `MOVED_CALLS_FROM` and `MOVED_CALLS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the callees of each program.
const HEAD: &str = "effect Log { fn log(m: i64) }
effect Ask { fn ask(k: u64) -> u64 }
effect M { multi fn m() -> bool }
effect Wm { multi fn wm(k: u64) -> u64 }
effect Wq { fn wq(k: u64) -> u64 }
struct H { f: fn() }
struct Ct { n: Vec<u64> }
struct St { k: u64 }
struct Buf { items: Vec<u64> }
fn yes() -> bool { true }
fn wrun() { wq(1); () }
fn call(f: fn()) { f() }
fn two(f: fn(), g: fn()) { f(); g() }
fn keep(f: fn()) -> fn() { f }
fn around(f: fn()) -> fn() { || f() }
fn gen<T>(x: T, f: fn()) { f(); let y = x }
fn field(h: &H) { let g = h.f; g() }
fn of_field(h: &H) -> fn() { || field(h) }
fn gives_field(h: &H) -> fn() -> fn() { || h.f }
fn first(v: &Vec<fn()>) { let g = v[0]; g() }
fn deep(v: &Vec<&Vec<fn()>>) { let g = v[0][0]; g() }
fn eat(b: Buf) { print(b.items.len()) }
fn asks() { ask(1); () }
fn work() { log(1) }
fn reads(p: &Vec<u64>) { let r = &p[0]; m(); print(r) }
fn reads_part(c: &Rc<Ct>) { let r = &c.n[0]; m(); print(r) }
fn sees(p: &Vec<u64>) { print(p.len()) }
fn on(f: fn(&Vec<u64>), p: &Vec<u64>) { f(p) }
fn fails(g: fn()) / fail { g(); fail(\"x\") }
";

/// The base programs that have a fault: the code of `main`, with the marked
/// call between `«` and `»`. The items before `main` are in the first part.
const FAULTY: [(&str, &str); 14] = [
    // A clause that a callee runs clears the list of `r`.
    ("", "let v = [1, 2]; let r = &v[0]; handle Log { fn log(m) { v.clear(); resume(()) } } in { «work()» }; print(r)"),
    ("", "let v = [1, 2]; let r = &v[0]; handle Log { fn log(m) { v.clear(); resume(()) } } in { let h = H { f: || log(1) }; «field(&h)» }; print(r)"),
    ("", "let v = [1, 2]; let r = &v[0]; let l = [|| v.clear()]; «first(&l)»; print(r)"),
    // A variable that gets another function value.
    ("fn calm() { }\n", "let v = [1, 2]; let g = calm; g = work; handle Log { fn log(m) { v.clear(); resume(()) } } in { let r = &v[0]; «g()»; print(r) }"),
    // The second resume runs the code after a change again.
    ("fn step(p: &Vec<u64>) / M, mut(p) { «reads(p)»; p.clear() }\n", "let p = [1]; handle M { fn m() { resume(true); resume(false) } } in { step(&p) }"),
    ("fn step(f: fn(&Vec<u64>), p: &Vec<u64>) / M, mut(p) { «f(p)»; p.clear() }\n", "let p = [1]; handle M { fn m() { resume(true); resume(false) } } in { step(reads, &p) }"),
    ("fn step(f: fn(&Vec<u64>), p: &Vec<u64>) / M, mut(p) { «on(f, p)»; p.clear() }\n", "let p = [1]; handle M { fn m() { resume(true); resume(false) } } in { step(|q: &Vec<u64>| reads(q), &p) }"),
    ("", "let c = Rc.new(Ct { n: [1] }); let d = c.clone(); handle M { fn m() { resume(true); d.n.clear(); resume(false) } } in { «reads_part(&c)» }"),
    // A closure that moves a value runs two times.
    ("", "let b = Buf { items: [1] }; let fs = Vec.new(); fs.push(|| eat(b)); «first(&fs)»; first(&fs)"),
    ("", "let b = Buf { items: [1] }; let fs = Vec.new(); fs.push(|| eat(b)); let r = [&fs]; «deep(&r)»; first(&fs)"),
    // A clause and a task use one place.
    ("", "let st = St { k: 0 }; scope { s => handle Fail { fn fail(m) { print(st.k) } } in { «fails(|| { s.spawn(|| st.k += 1); () })» } }"),
    ("fn both(f: fn(), v: &Vec<u64>) / async, mut(v) { scope { s => s.spawn(|| f()); handle Ask { fn ask(k) { v.clear(); resume(1) } } in { «asks()» }; () } }\n", "let w = [1, 2]; both(|| print(w.len()), &w)"),
    ("fn both(f: fn(), v: &Vec<u64>) / async, mut(v) { scope { s => handle Ask { fn ask(k) { s.spawn(|| v.clear()); resume(1) } } in { asks() }; «f()»; () } }\n", "let w = [1, 2]; both(|| print(w.len()), &w)"),
    ("", "let st = St { k: 0 }; scope { s => handle Ask { fn ask(k) { s.spawn(|| st.k += 1); resume(1) } } in { asks(); «print(st.k)» }; () }"),
];

/// The base programs that have no fault.
const CLEAN: [(&str, &str); 7] = [
    ("", "let v = [1, 2]; let r = &v[0]; handle Log { fn log(m) { print(v.len()); resume(()) } } in { «work()» }; print(r)"),
    ("", "let v = [1, 2]; let u = [1]; let r = &v[0]; handle Log { fn log(m) { u.clear(); resume(()) } } in { let h = H { f: || log(1) }; «field(&h)» }; print(r)"),
    ("", "let v = [1, 2]; let l = [|| v.clear()]; «first(&l)»; print(v.len())"),
    ("fn step(p: &Vec<u64>) / M, mut(p) { m(); «sees(p)»; p.clear() }\n", "let p = [1]; handle M { fn m() { resume(true); resume(false) } } in { step(&p) }"),
    ("fn step(p: &Vec<u64>) / M, mut(p) { «on(sees, p)»; m(); p.clear() }\n", "let p = [1]; handle M { fn m() { resume(true) } } in { step(&p) }"),
    ("", "let b = Buf { items: [1] }; let fs = Vec.new(); fs.push(|| print(b.items.len())); «first(&fs)»; first(&fs)"),
    ("", "let st = St { k: 0 }; let o = St { k: 0 }; scope { s => handle Fail { fn fail(m) { print(o.k) } } in { «fails(|| { s.spawn(|| st.k += 1); () })» } }"),
];

/// Code that runs the call `@` one time.
const AROUND: [&str; 26] = [
    "{ let g = || { @ }; g() }",
    "call(|| { @ })",
    "{ let g = || { @ }; call(g) }",
    "{ let g = keep(|| { @ }); g() }",
    "{ let g = around(|| { @ }); g() }",
    "{ let q = || { || { @ } }; let g = q(); g() }",
    "{ let h = H { f: || { @ } }; let g = h.f; g() }",
    "{ let h = H { f: || { @ } }; field(&h) }",
    "{ let h = H { f: || { @ } }; let g = of_field(&h); g() }",
    "{ let h = H { f: || { @ } }; let q = gives_field(&h); let g = q(); g() }",
    "{ let h = H { f: || { @ } }; let q = || { || field(&h) }; let g = q(); g() }",
    "{ let l: Vec<fn()> = [|| { @ }]; let g = l[0]; g() }",
    "{ let l: Vec<fn()> = [|| { @ }]; first(&l) }",
    "gen(1, || { @ })",
    "two(|| { @ }, || { () })",
    "two(|| { () }, || { @ })",
    "for i in 0..1 { @ }",
    "if yes() { @ }",
    "handle Wm { fn wm(k) { resume(1) } } in { @; let x = wm(1); () }",
    "handle Wm { fn wm(k) { resume(1) } } in { let x = wm(1); @; () }",
    "handle Wq { fn wq(k) { resume(1) } } in { @; () }",
    "handle Wq { fn wq(k) { @; resume(1) } } in { wrun() }",
    "handle Wq { fn wq(k) { resume(1); @ } } in { wrun(); () }",
    "handle Wq { fn wq(k) { @ } } in { wrun() }",
    "scope { t => @; () }",
    "{ let g = if yes() { || { @ } } else { || { () } }; g() }",
];

/// `text` with the marked call in 0 to 3 of the forms of [`AROUND`].
fn moved(rng: &mut Rng, text: &str) -> String {
    let Some((before, rest)) = text.split_once('«') else {
        return text.to_string();
    };
    let (call, after) = rest.split_once('»').expect("the end of the call");
    let mut code = call.to_string();
    for _ in 0..rng.below(4) {
        code = rng.pick(&AROUND).replace('@', &code);
    }
    format!("{before}{code}{after}")
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let (kind, (items, main)) = if rng.chance(75) {
        ("a fault", rng.pick(&FAULTY))
    } else {
        ("clean", rng.pick(&CLEAN))
    };
    let base = kind == "clean" && rng.chance(10);
    if base {
        let items = items.replace(['«', '»'], "");
        let main = main.replace(['«', '»'], "");
        let text = format!("{HEAD}{items}fn main() {{ {main} }}\n");
        return (text, "clean base".to_string());
    }
    let items = moved(&mut rng, items);
    let main = moved(&mut rng, main);
    let text = format!("{HEAD}{items}fn main() {{ {main} }}\n");
    (text, kind.to_string())
}

#[test]
fn a_moved_call_keeps_its_fault() {
    let results = outcomes("MOVED_CALLS", 3000, program);
    assert_faults("MOVED_CALLS", &results);
    // The checker finds each base program that has a fault.
    let missed: Vec<u64> = results
        .iter()
        .filter(|(c, o)| c.kind == "a fault" && !o.rejected)
        .map(|(c, _)| c.seed)
        .collect();
    assert!(missed.is_empty(), "accepted: {missed:?}");
    // The checker accepts each base program that has no fault.
    let refused: Vec<u64> = results
        .iter()
        .filter(|(c, o)| c.kind == "clean base" && o.rejected)
        .map(|(c, _)| c.seed)
        .collect();
    assert!(refused.is_empty(), "refused: {refused:?}");
}
