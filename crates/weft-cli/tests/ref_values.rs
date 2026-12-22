//! A differential test of the places of the checker: references, moves and
//! linear values (W0301, W0302, W0312, W0405, W0503, W0601), against the
//! oracle of the interpreter.
//!
//! The test makes each program of a small set of shapes. A reference case
//! has an owner (`OWNERS`: a `Vec` local, a field of a struct, a part of a
//! tuple, an element of a `Vec` of `Vec`, the payload of an enum value, a
//! field of an `Rc` object, a reference parameter), a reference `r` to its
//! first element (`MAKERS`: directly, through a call, a branch, a loop, an
//! `Option`, a tuple, a reference to the `Vec`, a `resume`), an action on
//! the owner (`OPS`: a push, a pop, a clear, a write of an element, a new
//! value of the place or of the owner, a move, a change of another part, a
//! call that reads or changes the place, a closure that changes it, a
//! change through an alias, a new value of `r` in a block, a clause that
//! changes the owner while its parameter points into it), a frame of the
//! action (`WRAPS`: a branch, a loop, a block, a clause before or after its
//! `resume`, a handled body, a `multi` handler, a closure that a callee
//! runs one time, zero times or two times, a task, a task that runs while
//! the site reads `r`, a joined task, a `fork`, an early `return`), a use
//! of `r` (`USES`: a read, a call, a copy, a closure, a tuple, a `Vec`, an
//! `Option`, a generic call, a new value of `r` before the read), and a
//! frame around all of it (`OUTERS`). A move case has a value (`VALUES`: a
//! `Vec`, a linear value, a part of a struct, a linear value in an
//! `Option`, an `Rc` handle; a part with a new value of another part, of
//! a part above it or below it, a part of a tuple and a payload), an
//! action on it (`MOVES`: a move, a move and a new value, a new value, a
//! read, a move into a local, a closure or a `Vec`, a move or a new value
//! in a closure or in a clause, a move on one branch and a new value on
//! the other) in the same frames, and what the site does after it
//! (`AFTERS`).
//! `kept` selects the parts of the product that the test makes. A late case
//! (`late_cases`) is a move case of a linear value in a frame of a local
//! handler whose clause resumes first, with a `main` that runs it in a
//! `with_timeout` block whose deadline passed: an interrupt of the task is
//! pending while the handler runs.
//!
//! `main` runs `case(c, d)` for each value of the branch conditions, with
//! `--unchecked --oracle`. Each program where the oracle finds a fault
//! must have a checker error (soundness). Each program that the checker
//! accepts and whose run has no fault also runs with `--fact-oracle`: the
//! facts must cover what the run does. The test prints the count of
//! programs that the checker rejects and that the oracle runs with no
//! fault (false positives), with a histogram: that count need not be 0.
//! `REF_VALUES_FP=1` prints each false positive.
//!
//! A second test runs the proof certificates of track P on each case. A
//! body with no proof whose function the checker accepts is in the
//! soundness gap. The count of these bodies must not grow (`GAP_BODIES`).
//! `REF_VALUES_GAP=1` prints each body of the gap with its reason, and
//! `REF_VALUES_ONLY=text` keeps only the cases whose name has `text`.
//!
//! The two tests use the same outcomes (`outcomes`): one check of each
//! program (`differential`). The workspace builds the crates of the
//! checker and of the interpreter with optimization in the test profile
//! (`Cargo.toml`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::{check, check_text, gap_of, run_error};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

const HEAD: &str = "struct S { a: Vec<u64>, b: Vec<u64> }
struct Cell2 { items: Vec<u64>, n: u64 }
struct T { s: S, c: Vec<u64> }
linear struct Tx { id: u64 }
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn peek(t: &Tx) -> u64 { t.id }
fn eat(o: Option<Tx>) { match o { Some(t) => rollback(t), None => () } }
fn peek_opt(o: &Option<Tx>) -> bool { match o { Some(t) => true, None => false } }
fn grow(v: &Vec<u64>) / mut(v) { v.push(9) }
fn grow_if(v: &Vec<u64>, d: bool) / mut(v) { if d { v.push(9) } }
fn touch(v: &Vec<u64>) / mut(v) { }
fn look(v: &Vec<u64>) { print(v.len()) }
fn show(x: &u64) { print(x) }
fn give(v: Vec<u64>) { }
fn give_s(s: S) { }
fn give_p(p: (Vec<u64>, Vec<u64>)) { }
fn give_w(w: Vec<Vec<u64>>) { }
fn give_o(o: Option<Vec<u64>>) { }
fn give_rc(h: Rc<Cell2>) { }
fn first(v: &Vec<u64>) -> &u64 in v[] { &v[0] }
fn id_vec(v: &Vec<u64>) -> &Vec<u64> in v { v }
fn elem_reader(r: &u64) -> fn() { || print(r) }
fn id<T>(x: T) -> T { x }
fn mkrc() -> Rc<Cell2> { Rc.new(Cell2 { items: [1, 2], n: 4 }) }
fn apply(f: fn()) { f() }
fn hold(f: fn()) { }
fn twice(f: fn()) { f(); f() }
effect Tick { fn tick() }
effect M { multi fn m() }
effect Sh { fn sh(x: &u64) }
fn relay(x: &u64) / Sh { sh(x) }
effect Fetch { fn fetch() -> &u64 }
";

/// An owner of the place that `r` points into.
struct Owner {
    name: &'static str,
    /// The code that makes the owner.
    setup: &'static str,
    /// The `Vec` place that `r` points into (`P` in [`OPS`]).
    place: &'static str,
    /// A new value of the whole owner.
    renew: &'static str,
    /// A move of the whole owner.
    give: &'static str,
    /// A change of another part of the owner, if it has one.
    other: Option<&'static str>,
    /// A move of the place itself is valid code.
    movable: bool,
    /// The owner is a reference parameter of `inner`, which `case` calls.
    param: bool,
}

const OWNERS: [Owner; 7] = [
    Owner {
        name: "vec",
        setup: "let v = [1, 2]",
        place: "v",
        renew: "v = [5, 6]",
        give: "give(v)",
        other: None,
        movable: true,
        param: false,
    },
    Owner {
        name: "field",
        setup: "let s = S { a: [1, 2], b: [3, 4] }",
        place: "s.a",
        renew: "s = S { a: [5, 6], b: [7, 8] }",
        give: "give_s(s)",
        other: Some("s.b.push(9)"),
        movable: true,
        param: false,
    },
    Owner {
        name: "tuple",
        setup: "let p = ([1, 2], [3, 4])",
        place: "p.0",
        renew: "p = ([5, 6], [7, 8])",
        give: "give_p(p)",
        other: Some("p.1.push(9)"),
        movable: true,
        param: false,
    },
    Owner {
        name: "nested",
        setup: "let w = [[1, 2], [3, 4]]",
        place: "w[0]",
        renew: "w = [[5, 6], [7, 8]]",
        give: "give_w(w)",
        other: Some("w.push([9, 9])"),
        movable: false,
        param: false,
    },
    Owner {
        name: "enum",
        setup: "let o = Some([1, 2])",
        place: "o.Some",
        renew: "o = Some([5, 6])",
        give: "give_o(o)",
        other: None,
        movable: true,
        param: false,
    },
    Owner {
        name: "rc",
        setup: "let a = mkrc()",
        place: "a.items",
        renew: "a = mkrc()",
        give: "give_rc(a)",
        other: Some("a.n = 5"),
        movable: false,
        param: false,
    },
    Owner {
        name: "param",
        setup: "print(0)",
        place: "v",
        renew: "v.clear()",
        give: "v.clear()",
        other: None,
        movable: false,
        param: true,
    },
];

/// The actions on the owner: `P` is the place of the owner, `RENEW`, `GIVE`
/// and `OTHER` are the code of [`Owner`].
const OPS: [(&str, &str); 37] = [
    ("none", "print(0)"),
    ("push", "P.push(9)"),
    ("pop", "let q = P.pop()"),
    ("clear", "P.clear()"),
    ("set", "P[0] = 7"),
    ("setother", "P[1] = 7"),
    ("renewplace", "P = [5, 6]"),
    ("renew", "RENEW"),
    ("give", "GIVE"),
    ("move", "give(P)"),
    ("other", "OTHER"),
    ("look", "look(&P)"),
    ("grow", "grow(&P)"),
    ("growif", "grow_if(&P, d)"),
    ("touch", "touch(&P)"),
    ("clo", "let f = || P.push(9)\n    f()"),
    ("clonot", "let f = || P.push(9)"),
    ("rebind", "{ let y = [7, 8]\n    r = &y[0] }"),
    ("keep", "let b = a.clone()\n    a = mkrc()"),
    ("alias", "let b = a.clone()\n    b.items.push(9)"),
    ("via", "let m = &P\n    m.push(9)"),
    ("viaret", "let m = id_vec(&P)\n    m.push(9)"),
    ("cloalias", "let f = || P.push(9)\n    let g = f\n    g()"),
    ("clovec", "let fs = [|| P.push(9)]\n    let f0 = fs[0]\n    f0()"),
    ("forread", "for e in P[] { print(e) }"),
    ("forpush", "for e in [1] { P.push(9) }"),
    ("swap", "let y = P\n    P = y"),
    (
        "clauseref",
        "handle Sh { fn sh(x) { P.push(9)\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "clausemove",
        "handle Sh { fn sh(x) { give(P)\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "clausemovenew",
        "handle Sh { fn sh(x) { give(P)\n    P = [5, 6]\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "clauseswap",
        "handle Sh { fn sh(x) { let y = P\n    P = y\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "clauserenewplace",
        "handle Sh { fn sh(x) { P = [5, 6]\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "clauserenew",
        "handle Sh { fn sh(x) { RENEW\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "clausegive",
        "handle Sh { fn sh(x) { GIVE\n    print(x)\n    resume(()) } } in { sh(r) }",
    ),
    (
        "relaymove",
        "handle Sh { fn sh(x) { give(P)\n    print(x)\n    resume(()) } } in { relay(r) }",
    ),
    (
        "relayrenew",
        "handle Sh { fn sh(x) { RENEW\n    print(x)\n    resume(()) } } in { relay(r) }",
    ),
    (
        "relaygive",
        "handle Sh { fn sh(x) { GIVE\n    print(x)\n    resume(()) } } in { relay(r) }",
    ),
];

/// The frames of an action: `A` is the action and `U` the use after it.
/// The last field is the effect of a frame with a task (`async` or `par`).
const WRAPS: [(&str, &str, &str); 23] = [
    ("plain", "A\n    U", ""),
    ("if", "if c { A }\n    U", ""),
    ("else", "if c { print(0) } else { A }\n    U", ""),
    ("match", "match c { true => { A }, false => () }\n    U", ""),
    (
        "loop",
        "let i = 0\n    while i < 2 {\n    U\n    A\n    i = i + 1 }",
        "",
    ),
    (
        "loopif",
        "let i = 0\n    while i < 2 {\n    if c { A }\n    i = i + 1 }\n    U",
        "",
    ),
    ("block", "{ let z = 1\n    A }\n    U", ""),
    (
        "clause",
        "handle Tick { fn tick() { A\n    resume(()) } } in { tick() }\n    U",
        "",
    ),
    (
        "postresume",
        "handle Tick { fn tick() { resume(())\n    A } } in { tick() }\n    U",
        "",
    ),
    (
        "body",
        "handle Tick { fn tick() { resume(()) } } in { tick()\n    A\n    U }",
        "",
    ),
    (
        "multi",
        "handle M { fn m() { resume(()); resume(()) } } in { m()\n    U\n    A }",
        "",
    ),
    ("apply", "apply(|| { A })\n    U", ""),
    ("hold", "hold(|| { A })\n    U", ""),
    ("twice", "twice(|| { A })\n    U", ""),
    (
        "task",
        "scope { s2 => s2.spawn(|| { A }); () }\n    U",
        "async",
    ),
    (
        "race",
        "scope { s2 => s2.spawn(|| { A })\n    U\n    () }",
        "async",
    ),
    (
        "join",
        "scope { s2 => let h = s2.spawn(|| { A })\n    h.join()\n    U\n    () }",
        "async",
    ),
    (
        "racer",
        "scope { s2 => s2.spawn(|| { U })\n    A\n    () }",
        "async",
    ),
    (
        "break",
        "let i = 0\n    while i < 3 {\n    U\n    if i == 1 { break }\n    A\n    i = i + 1 }",
        "",
    ),
    ("return", "if c { U\n    return }\n    A\n    U", ""),
    (
        "joinif",
        "scope { s2 => let h = s2.spawn(|| { A })\n    if c { h.join() }\n    U\n    () }",
        "async",
    ),
    ("fork", "fork(|| { A }, || print(0))\n    U", "par"),
    ("forkrace", "fork(|| { A }, || { U })", "par"),
];

/// The uses of `r`: the code before the frame and the code at `U`.
const USES: [(&str, &str, &str); 15] = [
    ("print", "", "print(r)"),
    ("none", "", ""),
    ("show", "", "show(r)"),
    ("early", "print(r)", ""),
    ("copy", "let r2 = r", "print(r2)"),
    ("clo", "let g = || print(r)", "g()"),
    ("tuple", "let h = (r, 1)", "print(h.0)"),
    ("rebind", "", "r = &k\n    print(r)"),
    ("rebindif", "", "if d { r = &k }\n    print(r)"),
    ("maker", "let g = elem_reader(r)", "g()"),
    ("generic", "", "let r2 = id(r)\n    print(r2)"),
    ("vec", "let h = [r]", "print(h[0])"),
    (
        "opt",
        "let h = Some(r)",
        "match h { Some(q) => print(q), None => () }",
    ),
    ("cloret", "let g = || r", "print(g())"),
    (
        "clovec",
        "let gs = [|| print(r)]",
        "let g0 = gs[0]\n    g0()",
    ),
];

/// The frames and the actions of the cases with each use. The cases of the
/// other frames and actions have only the uses `print` and `none`.
const USE_WRAPS: [&str; 6] = ["plain", "if", "loop", "clause", "apply", "race"];
const USE_OPS: [&str; 12] = [
    "none", "push", "clear", "set", "renew", "give", "grow", "touch", "clo", "rebind", "other",
    "via",
];

/// The frames around the whole body of a reference case (`B`): none, a
/// closure that a callee runs, a handled body, a clause, a task, a loop and
/// a handled body of a `multi` handler. The last field is the effect of a
/// task.
const OUTERS: [(&str, &str, &str); 7] = [
    ("", "B", ""),
    ("inclo", "apply(|| {\n    B })", ""),
    (
        "inbody",
        "handle Tick { fn tick() { resume(()) } } in {\n    tick()\n    B }",
        "",
    ),
    (
        "inclause",
        "handle Tick { fn tick() {\n    B\n    resume(()) } } in { tick() }",
        "",
    ),
    (
        "intask",
        "scope { s3 => s3.spawn(|| {\n    B })\n    () }",
        "async",
    ),
    (
        "inloop",
        "let oi = 0\n    while oi < 2 {\n    B\n    oi = oi + 1 }",
        "",
    ),
    (
        "inmulti",
        "handle M { fn m() { resume(()); resume(()) } } in { m()\n    B }",
        "",
    ),
];

/// The frames of the cases in an outer frame of [`OUTERS`]. These cases
/// have only the maker `direct` and the use `print`.
const OUTER_WRAPS: [&str; 8] = [
    "plain", "if", "loop", "clause", "body", "multi", "apply", "race",
];

/// How the site makes `r`: the code that gives `r` its value, with `P` the
/// place of the owner.
const MAKERS: [(&str, &str); 10] = [
    ("direct", "let r = &P[0]"),
    ("call", "let r = first(&P)"),
    ("if", "let r = if c { &P[0] } else { &k }"),
    ("match", "let r = match d { true => &P[0], false => &k }"),
    ("late", "let r = &k\n    r = &P[0]"),
    (
        "loop",
        "let r = &k\n    let j = 0\n    while j < 1 { r = &P[0]\n    j = j + 1 }",
    ),
    (
        "opt",
        "let ro = Some(&P[0])\n    let r = match ro { Some(q) => q, None => &k }",
    ),
    ("pair", "let rp = (&P[0], 1)\n    let r = rp.0"),
    ("whole", "let pr = &P\n    let r = &pr[0]"),
    (
        "resume",
        "let r = &k\n    handle Fetch { fn fetch() { resume(&P[0]) } } in { r = fetch() }",
    ),
];

/// The owners and the frames of the cases with each maker other than
/// `direct`. These cases have only the use `print`.
const MAKER_OWNERS: [&str; 4] = ["vec", "field", "rc", "param"];
const MAKER_WRAPS: [&str; 8] = [
    "plain", "if", "loop", "clause", "body", "apply", "race", "racer",
];

/// A value of a move case: its name, the code that makes `x`, a read of
/// `x`, a move of `x`, a new value of `x`, and whether it is linear.
const VALUES: [(&str, &str, &str, &str, &str, bool); 10] = [
    (
        "vec",
        "let x = [1, 2]",
        "print(x.len())",
        "give(x)",
        "x = [3, 4]",
        false,
    ),
    (
        "lin",
        "let x = begin(1)",
        "print(peek(&x))",
        "rollback(x)",
        "x = begin(2)",
        true,
    ),
    (
        "part",
        "let x = S { a: [1, 2], b: [3, 4] }",
        "print(x.a.len())",
        "give(x.a)",
        "x.a = [5, 6]",
        false,
    ),
    (
        "partother",
        "let x = S { a: [1, 2], b: [3, 4] }",
        "print(x.a.len())",
        "give(x.a)",
        "x.b = [5, 6]",
        false,
    ),
    (
        "partdeep",
        "let x = T { s: S { a: [1, 2], b: [3, 4] }, c: [5] }",
        "print(x.s.a.len())",
        "give(x.s.a)",
        "x.s = S { a: [5, 6], b: [7, 8] }",
        false,
    ),
    (
        "partup",
        "let x = T { s: S { a: [1, 2], b: [3, 4] }, c: [5] }",
        "print(x.s.b.len())",
        "give_s(x.s)",
        "x.s.a = [5, 6]",
        false,
    ),
    (
        "parttup",
        "let x = ([1, 2], [3, 4])",
        "print(x.0.len())",
        "give(x.0)",
        "x.0 = [5, 6]",
        false,
    ),
    (
        "partenum",
        "let x = Some([1, 2])",
        "print(x.Some.len())",
        "give(x.Some)",
        "x.Some = [5, 6]",
        false,
    ),
    (
        "linopt",
        "let x = Some(begin(1))",
        "print(peek_opt(&x))",
        "eat(x)",
        "x = Some(begin(2))",
        true,
    ),
    (
        "rc",
        "let x = mkrc()",
        "print(x.n)",
        "give_rc(x)",
        "x = mkrc()",
        false,
    ),
];

/// The actions of a move case: `USE`, `GIVE` and `NEW` are the code of
/// [`VALUES`].
const MOVES: [(&str, &str); 19] = [
    ("none", "print(0)"),
    ("give", "GIVE"),
    ("givenew", "GIVE\n    NEW"),
    ("giveif", "GIVE\n    if d { NEW }"),
    ("new", "NEW"),
    ("use", "USE"),
    ("store", "let y = x"),
    ("storeback", "let y = x\n    x = y"),
    ("clo", "let f = || GIVE\n    f()"),
    ("clonot", "let f = || GIVE"),
    ("push", "let w = Vec.new()\n    w.push(x)"),
    ("clotwice", "let f = || GIVE\n    f()\n    f()"),
    ("return", "if d { GIVE\n    return }"),
    ("clonew", "GIVE\n    let f = || NEW\n    f()"),
    ("newclo", "let f = || GIVE\n    f()\n    NEW"),
    ("giveornew", "if d { GIVE } else { NEW }"),
    (
        "ticknew",
        "GIVE\n    handle Tick { fn tick() { NEW\n    resume(()) } } in { tick() }",
    ),
    (
        "tickgive",
        "handle Tick { fn tick() { GIVE\n    resume(()) } } in { tick() }\n    NEW",
    ),
    (
        "tickboth",
        "handle Tick { fn tick() { NEW\n    resume(()) } } in { tick()\n    GIVE\n    tick() }",
    ),
];

/// What a move case does after the frame.
const AFTERS: [(&str, &str); 4] = [
    ("use", "USE\n    GIVE"),
    ("give", "GIVE"),
    ("none", ""),
    ("renew", "NEW\n    GIVE"),
];

struct Case {
    name: String,
    /// The family (`ref` or `move`), the action and the frame, for the
    /// histogram of the false positives.
    shape: (String, String),
    src: String,
}

/// The row of `case` (and of `main`): the effects of the tasks of the
/// frames, and a change of the `Rc` group if the body makes one.
fn row(body: &str, effs: &[&str]) -> String {
    let mut row: Vec<&str> = effs.iter().copied().filter(|e| !e.is_empty()).collect();
    row.dedup();
    if body.contains("mkrc()") {
        row.push("mut(Cell2)");
    }
    if row.is_empty() {
        String::new()
    } else {
        format!(" / {}", row.join(", "))
    }
}

/// The program of a case: the head, `case` with the body `body`, and a
/// `main` that runs `case` with each value of `c` and `d`. With `param`,
/// `case` gives a reference to a local `Vec` to `inner`, whose body is
/// `body` (the place `v` is the parameter).
fn program(body: &str, effs: &[&str], param: bool) -> String {
    let main_row = row(body, effs);
    let runs = "case(true, true); case(true, false); case(false, true); case(false, false)";
    let case = if param {
        let inner = row(body, effs);
        let inner = if inner.is_empty() {
            " / mut(v)".to_string()
        } else {
            format!("{inner}, mut(v)")
        };
        format!(
            "fn inner(v: &Vec<u64>, c: bool, d: bool){inner} {{\n    {body}\n}}\n\
             fn case(c: bool, d: bool){main_row} {{\n    let v0 = [1, 2]\n    inner(&v0, c, d)\n    print(v0.len())\n}}\n"
        )
    } else {
        format!("fn case(c: bool, d: bool){main_row} {{\n    {body}\n}}\n")
    };
    format!("{HEAD}{case}fn main(){main_row} {{ {runs} }}\n")
}

/// The action `op` of [`OPS`] on owner `o`, if it is valid code for it.
fn op_of(o: &Owner, oname: &str, op: &str) -> Option<String> {
    Some(match (oname, o.other) {
        ("other", None) => return None,
        ("other", Some(x)) => x.to_string(),
        ("move" | "swap" | "clausemove" | "clausemovenew" | "clauseswap" | "relaymove", _)
            if !o.movable =>
        {
            return None
        }
        ("keep" | "alias", _) if o.name != "rc" => return None,
        ("renewplace" | "clauserenewplace", _) if o.param => return None,
        _ => op
            .replace("RENEW", o.renew)
            .replace("GIVE", o.give)
            .replace('P', o.place),
    })
}

/// Whether the test makes the reference case of the maker, the frame, the
/// use, the outer frame and the action: each frame with the uses `print`
/// and `none`; the other uses for the frames of [`USE_WRAPS`] and the
/// actions of [`USE_OPS`]; the other makers for the owners of
/// [`MAKER_OWNERS`] and the frames of [`MAKER_WRAPS`]; the outer frames
/// for the frames of [`OUTER_WRAPS`]. Each of the last three has only the
/// use `print`.
fn kept(o: &Owner, (mname, wname, uname, outer, oname): (&str, &str, &str, &str, &str)) -> bool {
    match (mname == "direct", outer.is_empty()) {
        (true, true) => {
            ["print", "none"].contains(&uname)
                || (USE_WRAPS.contains(&wname) && USE_OPS.contains(&oname))
        }
        (false, true) => {
            uname == "print" && MAKER_OWNERS.contains(&o.name) && MAKER_WRAPS.contains(&wname)
        }
        (true, false) => uname == "print" && !o.param && OUTER_WRAPS.contains(&wname),
        (false, false) => false,
    }
}

/// The reference cases (see [`kept`]).
fn ref_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for o in &OWNERS {
        for (oname, op) in OPS {
            let Some(op) = op_of(o, oname, op) else {
                continue;
            };
            for (mname, maker) in MAKERS {
                let maker = maker.replace('P', o.place);
                for (wname, wrap, task) in WRAPS {
                    for (uname, pre, post) in USES {
                        for (outer, frame, outer_task) in OUTERS {
                            if !kept(o, (mname, wname, uname, outer, oname)) {
                                continue;
                            }
                            let body = wrap.replace('A', &op).replace('U', post);
                            let pre = if pre.is_empty() {
                                String::new()
                            } else {
                                format!("{pre}\n    ")
                            };
                            let body =
                                format!("let k = 4\n    {}\n    {maker}\n    {pre}{body}", o.setup);
                            let body = frame.replace('B', &body);
                            let tag = |t: &str| {
                                if t.is_empty() || t == "direct" {
                                    String::new()
                                } else {
                                    format!("{t}_")
                                }
                            };
                            out.push(Case {
                                name: format!(
                                    "ref_{}{}_{}{oname}_{wname}_{uname}",
                                    tag(outer),
                                    o.name,
                                    tag(mname)
                                ),
                                shape: (format!("ref {oname}"), format!("ref {outer}{wname}")),
                                src: program(&body, &[task, outer_task], o.param),
                            });
                        }
                    }
                }
            }
        }
    }
    out
}

/// The move cases.
fn move_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (vname, setup, use_, give, new, _) in VALUES {
        let fill = |s: &str| {
            s.replace("USE", use_)
                .replace("GIVE", give)
                .replace("NEW", new)
        };
        for (mname, mv) in MOVES {
            let mv = fill(mv);
            for (wname, wrap, task) in WRAPS {
                for (aname, after) in AFTERS {
                    let body = wrap.replace('A', &mv).replace('U', &fill(after));
                    let body = format!("{setup}\n    {body}");
                    out.push(Case {
                        name: format!("move_{vname}_{mname}_{wname}_{aname}"),
                        shape: (format!("move {mname}"), format!("move {wname}")),
                        src: program(&body, &[task], false),
                    });
                }
            }
        }
    }
    out
}

/// The end of the name of a late case ([`late_cases`]).
const DEADLINE: &str = "_deadline";

/// The frames of a local handler whose clause resumes first, for the late
/// cases ([`late_cases`]).
const LATE_WRAPS: [&str; 3] = ["clause", "postresume", "body"];

/// The program `src` with a `main` that runs the cases in a `with_timeout`
/// block whose deadline passed (`sim.clock.advance`), with no check of the
/// task after it. The deadline holds at the next check of the task. A
/// resume of a local handler is a check only for the blocks that it puts
/// back (ADR 0010), so it does not abort a value that the handler spares
/// (`spared_at`).
fn late(src: &str) -> String {
    let runs = "case(true, true); case(true, false); case(false, true); case(false, false)";
    let old = format!("fn main() {{ {runs} }}");
    assert!(src.contains(&old), "a late case has a main with no row");
    src.replace(
        &old,
        &format!(
            "fn main() / clock {{ sim.run(seed: 1) {{ handle Fail {{ fn fail(m) {{ print(m) }} }} in {{ with_timeout(5.ms) {{ sim.clock.advance(10.ms)\n    {runs} }} }}\n    () }} }}"
        ),
    )
}

/// The move cases of the linear values in the frames of [`LATE_WRAPS`], with
/// a `main` of [`late`].
fn late_cases() -> Vec<Case> {
    move_cases()
        .into_iter()
        .filter(|c| {
            (c.name.starts_with("move_lin_") || c.name.starts_with("move_linopt_"))
                && LATE_WRAPS.contains(&c.shape.1.trim_start_matches("move "))
        })
        .map(|c| Case {
            name: format!("{}{DEADLINE}", c.name),
            shape: (c.shape.0, format!("{} deadline", c.shape.1)),
            src: late(&c.src),
        })
        .collect()
}

fn cases() -> Vec<Case> {
    let mut out = ref_cases();
    out.extend(move_cases());
    out.extend(late_cases());
    out
}

/// The result of one case.
struct Outcome {
    /// The checker rejects the program.
    rejected: bool,
    /// The error of the run, if the oracle finds a fault.
    fault: Option<String>,
    /// The text of the check.
    text: String,
    /// The bodies of the soundness gap.
    gap: Vec<String>,
    /// The failure of the fact oracle, for a program that the checker
    /// accepts and whose run has no fault.
    facts: Option<String>,
}

/// Checks a case, runs it and gets its proof coverage, with one check. A
/// program that the checker accepts and whose run has no fault runs again
/// with the fact oracle (`--fact-oracle`).
fn outcome(c: &Case, d: &Path) -> Outcome {
    let p = d.join(format!("{}.wf", c.name));
    std::fs::write(&p, &c.src).unwrap();
    let (pkg, checked) = check(&p);
    let fault = run_error(&pkg, &checked).map(|e| {
        // A run that stops for another reason is a bug of the test.
        assert!(
            matches!(
                e.kind,
                weft_interp::ErrorKind::Fault | weft_interp::ErrorKind::NoIr
            ),
            "{}: the run stops with {e}",
            c.name
        );
        e.to_string()
    });
    let facts = (fault.is_none() && checked.ok())
        .then(|| differential::run_with(&pkg, &checked, true))
        .flatten()
        .map(|e| e.to_string());
    Outcome {
        rejected: !checked.ok(),
        fault,
        text: check_text(&pkg, &checked),
        gap: gap_of(&checked),
        facts,
    }
}

/// The cases and their outcomes, computed one time for the two tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| {
        let only = std::env::var("REF_VALUES_ONLY").unwrap_or_default();
        let all: Vec<Case> = cases()
            .into_iter()
            .filter(|c| c.name.contains(&only))
            .collect();
        let d = differential::dir("ref_values");
        let done = differential::in_parallel(&all, |c| outcome(c, &d));
        all.into_iter().zip(done).collect()
    })
}

/// The codes of the errors of a check, in order and with no repeats.
fn codes(text: &str) -> String {
    let mut codes = std::collections::BTreeSet::new();
    for l in text.lines() {
        if let Some(rest) = l.strip_prefix("error[") {
            codes.insert(rest.split(']').next().unwrap_or("?").to_string());
        }
    }
    codes.into_iter().collect::<Vec<_>>().join(",")
}

/// Prints the counts of a histogram, the largest first.
fn print_hist(title: &str, hist: BTreeMap<String, usize>) {
    let mut top: Vec<_> = hist.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    eprintln!("{title}:");
    for (k, n) in &top {
        eprintln!("  {n:5} {k}");
    }
}

#[test]
fn each_fault_of_a_place_is_an_error() {
    let results = outcomes();
    let mut holes = Vec::new();
    let mut bad = Vec::new();
    let mut fps = 0;
    let mut by_action: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_frame: BTreeMap<String, usize> = BTreeMap::new();
    for (c, o) in results {
        let (name, text) = (&c.name, &o.text);
        // A program that does not type-check, or with an effect that no
        // handler handles, is a bug of the test.
        if ["error[W00", "error[W01", "error[W08"]
            .iter()
            .any(|c| text.contains(c))
            || text.contains("which the signature does not allow")
        {
            bad.push(format!("{name}:\n{text}"));
        }
        if let (Some(e), false) = (&o.fault, o.rejected) {
            holes.push(format!("{name}: {e}"));
        }
        if o.rejected && o.fault.is_none() {
            fps += 1;
            if std::env::var_os("REF_VALUES_FP").is_some() {
                eprintln!("fp: {name}: {}", codes(text));
            }
            let k = codes(text);
            *by_action.entry(format!("{} {k}", c.shape.0)).or_default() += 1;
            *by_frame.entry(format!("{} {k}", c.shape.1)).or_default() += 1;
        }
    }
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    eprintln!(
        "ref values: {} programs, {faults} with a fault, {fps} rejected with no fault (false positives)",
        results.len()
    );
    let facts: Vec<String> = results
        .iter()
        .filter_map(|(c, o)| o.facts.as_ref().map(|f| format!("{}: {f}", c.name)))
        .collect();
    eprintln!(
        "ref values: {} failures of the fact oracle on accepted programs with no fault",
        facts.len()
    );
    print_hist("false positives by action and error", by_action);
    print_hist("false positives by frame and error", by_frame);
    assert!(
        bad.is_empty(),
        "{} programs do not type-check:\n{}",
        bad.len(),
        bad.iter().take(5).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        facts.is_empty(),
        "the fact oracle fails on accepted programs ({}):\n{}",
        facts.len(),
        facts.join("\n")
    );
    assert!(
        holes.is_empty(),
        "the oracle faults, the checker accepts ({}):\n{}",
        holes.len(),
        holes.join("\n")
    );
}

/// The most bodies of the cases that have no proof while the checker
/// accepts their function (the soundness gap of track P), at the last
/// count. When a change closes a part of the gap, decrease the count.
///
/// The first count is 551, each in `case` or `inner` of a program that the
/// checker accepts. The glue of the writes into the payload of an enum
/// value (246) and of the references into an `Rc` object from a call, a
/// `resume`, a closure or a reference to a field (186) closes 432 of them
/// (`docs/plan/core-ir.md` 6, "Writes into a variant payload and results
/// through an `Rc` handle as built"). The count is then 119. A version of
/// a captured reference that a closure body or a clause body gives a new
/// value closes 91 more (`docs/plan/core-ir.md` 6, "New values of a
/// captured reference in another body as built"): 56 "no version fits the
/// binding", 34 "a closure value that captures a reference with more
/// places" and 1 "a change of a place with no reference to it". The count
/// was then 28, each "a value that a local handler spares": a linear value
/// in a handled body, or in a clause after its `resume`. The near
/// capabilities of the effects model (`Sig::near` in `proofs/effects`: a
/// perform through the handler of a body whose clauses resume first does
/// not abort) close them. The count is now 0.
const GAP_BODIES: usize = 0;

/// The proof coverage of the cases: each body with no proof whose function
/// the checker accepts is in the gap. The count must not grow.
#[test]
fn the_proof_gap_of_the_ref_values_does_not_grow() {
    let results = outcomes();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut gap = 0;
    // The function `case` of a late case is the function of its move case,
    // so the late cases do not count again.
    for (c, o) in results.iter().filter(|(c, _)| !c.name.ends_with(DEADLINE)) {
        for b in &o.gap {
            gap += 1;
            let why = b.split_once("] ").map_or(b.as_str(), |(_, w)| w);
            *reasons.entry(why.to_string()).or_default() += 1;
            if std::env::var_os("REF_VALUES_GAP").is_some() {
                eprintln!("gap: {}: {b}", c.name);
            }
        }
    }
    eprintln!(
        "ref values: {} programs, soundness gap: {gap} bodies",
        results.len()
    );
    print_hist("the gap by reason", reasons);
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the ref values grows: {gap}, at most {GAP_BODIES}"
    );
}
