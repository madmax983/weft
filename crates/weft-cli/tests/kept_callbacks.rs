//! A differential test of the checker for function values of a caller that a
//! task captures, also if the task does not run them.
//!
//! `t` gets a function value (or a value that holds one) and gives it to a
//! task of a scope or to a branch of a `fork`. The task keeps it, reads the
//! value that holds it, gives it to another function, or runs it. The value
//! can hold an `rc` handle, so it must stay on the thread of the caller: the
//! branch of a `fork` is an error, and the task of a scope is pinned (the
//! oracle finds a stealable task that reaches an `rc` handle).
//!
//! The same programs with a value that holds no handle must be accepted.
//! `KEPT_CALLBACKS=1` prints each case.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::{check, check_text, dir, in_parallel, run_error};

/// The types and functions of each program.
const HEAD: &str = r"struct N { n: u64 }
struct Q { f: fn(), k: u64 }
fn mk(f: fn()) -> fn() { || f() }
fn run(f: fn()) { f() }
fn take(f: fn()) { () }
fn keep(f: &fn()) { () }
";

/// The parameter of `t`: a name, its type, the argument for the function
/// value `$`, and the code of the task.
type Shape = (
    &'static str,
    &'static str,
    &'static str,
    &'static [&'static str],
);

/// The parameters and the code of the task for each of them.
const SHAPES: &[Shape] = &[
    (
        "value",
        "fn()",
        "$",
        &[
            "let g = p",
            "p()",
            "keep(&p)",
            "take(p)",
            "run(p)",
            "let g = mk(p)",
            "let g = mk(p); g()",
            "let g = || p()",
            "let g = || p(); g()",
        ],
    ),
    (
        "field",
        "Q",
        "Q { f: $, k: 1 }",
        &["let g = p", "let g = p.f", "let g = p.f; g()"],
    ),
    (
        "field behind a reference",
        "&Q",
        "&(Q { f: $, k: 1 })",
        &["let g = p", "let g = p.f", "let g = p.f; g()"],
    ),
    (
        "list",
        "Vec<fn()>",
        "[$]",
        &["print(p.len())", "let g = p[0]", "let g = p[0]; g()"],
    ),
    (
        "list behind a reference",
        "&Vec<fn()>",
        "&[$]",
        &["print(p.len())", "let g = p[0]", "let g = p[0]; g()"],
    ),
    ("option", "Option<fn()>", "Some($)", &["let g = p"]),
    ("reference", "&fn()", "&($)", &["let g = p"]),
];

/// How `main` gives the value to `t`.
const CALLS: &[(&str, &str, &str)] = &[
    ("a call", "", "t($)"),
    (
        "a second function",
        "fn u(p: %) / par, async { t(p) }\n",
        "u($)",
    ),
    ("a function value", "", "let h = t; h($)"),
    ("a closure", "", "let h = |x: %| t(x); h($)"),
];

/// One program.
struct Case {
    name: String,
    /// The task is a branch of a `fork`.
    fork: bool,
    /// The function value holds an `rc` handle.
    handle: bool,
    src: String,
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for &(shape, ty, arg, codes) in SHAPES {
        for &code in codes {
            for &(how, helper, call) in CALLS {
                for (fork, handle) in [(false, false), (false, true), (true, false), (true, true)] {
                    let task = if fork {
                        format!("let (x, y) = fork(|| {{ {code}; () }}, || print(1)); ()")
                    } else {
                        format!("scope {{ s => s.spawn(|| {{ {code}; () }}); () }}")
                    };
                    let f = if handle {
                        "|| print(a.n)"
                    } else {
                        "|| print(2)"
                    };
                    let call = call.replace('$', arg).replace('$', f).replace('%', ty);
                    let src = format!(
                        "{HEAD}fn t(p: {ty}) / par, async {{ {task} }}\n{}fn main() / par, async \
                         {{\n    let a = Rc.new(N {{ n: 1 }})\n    {call}\n    print(a.n)\n}}\n",
                        helper.replace('%', ty)
                    );
                    out.push(Case {
                        name: format!("{shape}, `{code}`, {how}, fork {fork}, handle {handle}"),
                        fork,
                        handle,
                        src: src.replace("; ", "\n    "),
                    });
                }
            }
        }
    }
    out
}

#[test]
fn a_value_with_a_handle_stays_on_its_thread() {
    let dir = dir("kept_callbacks");
    let cases: Vec<(usize, Case)> = cases().into_iter().enumerate().collect();
    let results = in_parallel(&cases, |(i, c)| {
        let path = dir.join(format!("k{i}.wf"));
        std::fs::write(&path, &c.src).unwrap();
        let (pkg, checked) = check(&path);
        let text = check_text(&pkg, &checked);
        (text, run_error(&pkg, &checked).map(|e| e.to_string()))
    });
    let mut bad = Vec::new();
    let mut handles = 0;
    for ((i, c), (text, fault)) in cases.iter().zip(&results) {
        if std::env::var_os("KEPT_CALLBACKS").is_some() {
            println!(
                "k{i} {}: {} {fault:?}",
                c.name,
                text.lines().next().unwrap_or("ok")
            );
        }
        let wanted = c.fork && c.handle;
        handles += usize::from(wanted);
        let other = text
            .lines()
            .any(|l| l.starts_with("error[") && !l.starts_with("error[W0401]"));
        let ok = if wanted {
            text.contains("error[W0401]") && !other
        } else {
            text.is_empty() && fault.is_none()
        };
        if !ok {
            bad.push(format!("k{i} {}: {text}{fault:?}\n{}", c.name, c.src));
        }
    }
    assert!(handles > 80, "{handles} programs must be an error");
    assert!(
        bad.is_empty(),
        "{} of {} programs are wrong:\n{}",
        bad.len(),
        cases.len(),
        bad.iter().take(5).cloned().collect::<Vec<_>>().join("\n")
    );
}
