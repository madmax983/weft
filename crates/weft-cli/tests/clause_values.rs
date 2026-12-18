//! A differential test of the facts of clauses that move or bind a linear
//! value of the site (`factgen::handlers`, `kept_on_a_path` and `renew`).
//!
//! The test makes each program of a small set of shapes: the value before
//! the `handle` (live, `None`, moved), the body of each clause (a move, a
//! move and a new live value, a move and `None`, a move and a new value on
//! one branch, a new value with no move, no change, a read), how the
//! callee runs the clauses (one clause once, zero times or once, two times
//! in a row, in a loop; two clauses on two branches, or one after the
//! other), and what the site does after the `handle`
//! (it consumes the value, it leaves it, or it reads a reference that it
//! took before the `handle` and then consumes the value). It checks each
//! program and runs `main` with `--unchecked --oracle` for each value of
//! the branch conditions. Each program where the oracle finds a fault must
//! have a checker error (soundness). The test prints the count of programs
//! that the checker rejects and that the oracle runs with no fault (false
//! positives): that count need not be 0.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

const HEAD: &str = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
fn peek(o: &Option<Tx>) -> bool { match o { Some(x) => true, None => false } }
effect Ops { fn one(), fn two() }
fn work(c: bool) / Ops { if c { one() } else { two() } }
effect One { fn solo() }
fn work1() / One { solo() }
fn twice() / One { solo(); solo() }
fn looped() / One {
    let i = 0
    while i < 2 { solo(); i = i + 1 }
}
fn both() / Ops { one(); two() }
fn maybe(c: bool) / One { if c { solo() } }
";

/// The value of `t` before the `handle`.
const INITS: [(&str, &str); 3] = [
    ("live", "let t = Some(begin(1))"),
    ("none", "let t: Option<Tx> = None"),
    ("moved", "let t = Some(begin(1))\n    eat(t)"),
];

/// The body of a clause, before its `resume`.
const BODIES: [(&str, &str); 7] = [
    ("move", "eat(t)"),
    ("renew", "eat(t); t = Some(begin(2))"),
    ("empty", "eat(t); t = None"),
    ("branch", "eat(t); if d { t = Some(begin(2)) }"),
    ("over", "t = Some(begin(3))"),
    ("none", "print(0)"),
    ("read", "print(peek(&t))"),
];

/// How the handled code performs the operations: for one clause, once, two
/// times in a row, or in a loop; for two clauses, one of them on a branch,
/// or the two in a row.
const CALLEES: [(&str, usize, &str); 6] = [
    ("", 1, "work1()"),
    ("maybe", 1, "maybe(c)"),
    ("twice", 1, "twice()"),
    ("loop", 1, "looped()"),
    ("", 2, "work(c)"),
    ("seq", 2, "both()"),
];

/// What the site does after the `handle`: the code before and after it.
const AFTERS: [(&str, &str, &str); 3] = [
    ("consume", "", "eat(t)"),
    ("leave", "", ""),
    ("ref", "let r = &t\n    ", "print(peek(r))\n    eat(t)"),
];

struct Case {
    name: String,
    src: String,
    /// The values of `(c, d)` for each run of the oracle.
    runs: Vec<(bool, bool)>,
}

fn case(init: &str, bodies: &[&str], run: &str, after: (&str, &str)) -> String {
    let mut s = String::from(HEAD);
    let clauses = match bodies {
        [one] => format!("        fn solo() {{ {one}; resume(()) }}\n"),
        [one, two] => format!(
            "        fn one() {{ {one}; resume(()) }}\n        fn two() {{ {two}; resume(()) }}\n"
        ),
        _ => unreachable!(),
    };
    let eff = if bodies.len() == 1 { "One" } else { "Ops" };
    let _ = write!(
        s,
        "fn case(c: bool, d: bool) {{\n    {init}\n    {}handle {eff} {{\n{clauses}    }} in {{ {run} }}\n    {}\n}}\n",
        after.0, after.1
    );
    s
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (iname, init) in INITS {
        for (aname, pre, post) in AFTERS {
            let mut shapes: Vec<Vec<(&str, &str)>> = BODIES.iter().map(|b| vec![*b]).collect();
            for a in BODIES {
                for b in BODIES {
                    shapes.push(vec![a, b]);
                }
            }
            for (shape, (cname, arity, run)) in shapes
                .iter()
                .flat_map(|sh| CALLEES.iter().map(move |cl| (sh, *cl)))
                .filter(|(sh, cl)| sh.len() == cl.1)
            {
                let names: Vec<&str> = shape.iter().map(|b| b.0).collect();
                let bodies: Vec<&str> = shape.iter().map(|b| b.1).collect();
                // Only `work(c)` reads `c`.
                let two = (arity == 2 && cname.is_empty()) || cname == "maybe";
                let branch = bodies.iter().any(|b| b.contains("if d"));
                let mut runs = Vec::new();
                for c in [true, false] {
                    for d in [true, false] {
                        if (two || c) && (branch || d) {
                            runs.push((c, d));
                        }
                    }
                }
                let callee = if cname.is_empty() {
                    String::new()
                } else {
                    format!("{cname}_")
                };
                out.push(Case {
                    name: format!("{iname}_{callee}{}_{aname}", names.join("_")),
                    src: case(init, &bodies, run, (pre, post)),
                    runs,
                });
            }
        }
    }
    out
}

fn dir() -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join("clause_values");
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn weft(args: &[&str]) -> weft_cli::Output {
    let args: Vec<String> = args.iter().map(|a| (*a).to_string()).collect();
    weft_cli::run(&args).expect("command runs")
}

/// The result of one case: the checker rejects it, the oracle finds a fault
/// in a run, and the text of the check.
fn verdict(c: &Case, d: &Path) -> (bool, bool, String) {
    let base = d.join(format!("{}.wf", c.name));
    std::fs::write(
        &base,
        format!("{}fn main() {{ case(true, true) }}\n", c.src),
    )
    .unwrap();
    let checked = weft(&["check", &base.display().to_string()]);
    let rejected = checked.code != 0;
    let mut fault = false;
    for &(x, y) in &c.runs {
        let p = d.join(format!("{}_{x}_{y}.wf", c.name));
        std::fs::write(&p, format!("{}fn main() {{ case({x}, {y}) }}\n", c.src)).unwrap();
        let out = weft(&[
            "run",
            &p.display().to_string(),
            "--unchecked",
            "--oracle",
            "--seed",
            "1",
        ]);
        if out.code != 0 {
            fault = true;
        }
    }
    (rejected, fault, checked.text + &checked.stderr)
}

#[test]
fn each_fault_of_a_clause_value_is_an_error() {
    let all = cases();
    let d = dir();
    let results: Vec<(String, bool, bool, String)> = std::thread::scope(|s| {
        // Four threads, each with a part of the cases.
        let mut hs = Vec::new();
        for ch in all.chunks(all.len().div_ceil(4)) {
            let d = &d;
            hs.push(s.spawn(move || {
                ch.iter()
                    .map(|c| {
                        let (r, f, text) = verdict(c, d);
                        (c.name.clone(), r, f, text)
                    })
                    .collect::<Vec<_>>()
            }));
        }
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let mut holes = Vec::new();
    let mut fps = Vec::new();
    for (name, rejected, fault, text) in &results {
        // A program that does not type-check, or with an effect that no
        // handler handles, is a bug of the test.
        assert!(
            !["error[W00", "error[W01", "error[W08"]
                .iter()
                .any(|c| text.contains(c)),
            "{name} does not type-check:\n{text}"
        );
        if *fault && !rejected {
            holes.push(name.clone());
        }
        if *rejected && !fault {
            fps.push(name.clone());
        }
    }
    eprintln!(
        "clause values: {} programs, {} rejected with no fault (false positives): {fps:?}",
        results.len(),
        fps.len()
    );
    assert!(
        holes.is_empty(),
        "the oracle faults, the checker accepts: {holes:?}"
    );
}
