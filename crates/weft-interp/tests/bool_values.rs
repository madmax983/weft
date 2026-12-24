//! Random `bool` expressions in each place that gives a frame its value.
//!
//! A program that the checker accepts must run. Each expression can stop
//! early (`&&`, `||`), branch and abort, and its value is the value of a
//! function, a `return`, a closure, a handled body or a clause. The test runs
//! the program with the oracle checks on and compares the result with the
//! result of [`E::eval`].

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, missing_docs)]

use std::fmt::Write as _;

use proptest::prelude::*;
use weft_interp::{run_main, RunOptions};
use weft_sema::Options;

/// A `bool` expression over the parameters `a` and `b`.
#[derive(Clone, Debug)]
enum E {
    A,
    B,
    Lit(bool),
    /// `check(x)`: `x`, or an abort if `x` is false.
    Check(Box<Self>),
    /// An operation of the runtime that can abort: true.
    Clock,
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Eq(Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
    Match(Box<Self>, Box<Self>, Box<Self>),
    /// `{ let x = E; x && E }`.
    Block(Box<Self>, Box<Self>),
}

impl E {
    fn text(&self) -> String {
        match self {
            Self::A => "a".into(),
            Self::B => "b".into(),
            Self::Lit(v) => v.to_string(),
            Self::Check(x) => format!("check({})", x.text()),
            Self::Clock => "(Clock.now() >= 0.s)".into(),
            Self::Not(x) => format!("!({})", x.text()),
            Self::And(x, y) => format!("(({}) && ({}))", x.text(), y.text()),
            Self::Or(x, y) => format!("(({}) || ({}))", x.text(), y.text()),
            Self::Eq(x, y) => format!("(({}) == ({}))", x.text(), y.text()),
            Self::If(c, x, y) => {
                format!(
                    "(if ({}) {{ {} }} else {{ {} }})",
                    c.text(),
                    x.text(),
                    y.text()
                )
            }
            Self::Match(c, x, y) => format!(
                "(match ({}) {{ true => {}, false => {} }})",
                c.text(),
                x.text(),
                y.text()
            ),
            Self::Block(x, y) => format!("({{ let x = {}; x && ({}) }})", x.text(), y.text()),
        }
    }

    /// The value, or `None` if the expression aborts.
    fn eval(&self, a: bool, b: bool) -> Option<bool> {
        let ev = |e: &Self| e.eval(a, b);
        Some(match self {
            Self::A => a,
            Self::B => b,
            Self::Lit(v) => *v,
            Self::Check(x) => ev(x)?.then_some(true)?,
            Self::Clock => true,
            Self::Not(x) => !ev(x)?,
            Self::And(x, y) | Self::Block(x, y) => ev(x)? && ev(y)?,
            Self::Or(x, y) => ev(x)? || ev(y)?,
            Self::Eq(x, y) => ev(x)? == ev(y)?,
            Self::If(c, x, y) | Self::Match(c, x, y) => {
                if ev(c)? {
                    ev(x)?
                } else {
                    ev(y)?
                }
            }
        })
    }
}

fn expr() -> impl Strategy<Value = E> {
    let leaf = prop_oneof![
        Just(E::A),
        Just(E::B),
        any::<bool>().prop_map(E::Lit),
        Just(E::Clock),
        Just(E::Check(Box::new(E::A))),
        Just(E::Check(Box::new(E::B))),
    ];
    leaf.prop_recursive(4, 24, 3, |e| {
        let e = e.prop_map(Box::new);
        prop_oneof![
            e.clone().prop_map(E::Check),
            e.clone().prop_map(E::Not),
            (e.clone(), e.clone()).prop_map(|(x, y)| E::And(x, y)),
            (e.clone(), e.clone()).prop_map(|(x, y)| E::Or(x, y)),
            (e.clone(), e.clone()).prop_map(|(x, y)| E::Eq(x, y)),
            (e.clone(), e.clone(), e.clone()).prop_map(|(c, x, y)| E::If(c, x, y)),
            (e.clone(), e.clone(), e.clone()).prop_map(|(c, x, y)| E::Match(c, x, y)),
            (e.clone(), e).prop_map(|(x, y)| E::Block(x, y)),
        ]
    })
}

/// The program that gives the value of `e` from each kind of frame. Each
/// line of its output is one value, or `aborted`.
fn program(e: &E) -> String {
    let e = e.text();
    let mut s = format!(
        "effect Ask {{ fn ask() -> bool }}
fn check(x: bool) -> bool / fail {{
    if !x {{ fail(\"no\") }}
    true
}}
fn tail(a: bool, b: bool) -> bool / clock, fail {{ {e} }}
fn early(a: bool, b: bool) -> bool / clock, fail {{ return {e} }}
fn closure(a: bool, b: bool) -> bool / clock, fail {{
    let f = |a: bool, b: bool| {e}
    f(a, b)
}}
fn handled(a: bool, b: bool) -> bool / clock, fail {{
    handle Ask {{ fn ask() {{ resume(true) }} }} in {{ {e} }}
}}
fn clause(a: bool, b: bool) -> bool / clock, fail {{
    handle Ask {{ fn ask() {{ {e} }} }} in {{ Ask.ask() }}
}}
fn main() / io {{
"
    );
    for (a, b) in INPUTS {
        for f in FRAMES {
            let _ = writeln!(
                s,
                "    handle Fail {{ fn fail(m) {{ print(\"aborted\") }} }} in {{ print({f}({a}, {b})) }}"
            );
        }
    }
    s.push_str("}\n");
    s
}

const INPUTS: [(bool, bool); 4] = [(true, true), (true, false), (false, true), (false, false)];
const FRAMES: [&str; 5] = ["tail", "early", "closure", "handled", "clause"];

/// Checks and runs the program of `e`, and compares each value.
fn runs(e: &E) {
    let src = program(e);
    let checked = weft_check::check_source("bool.wf", &src, Options::default());
    assert!(checked.ok(), "{:?}\n{src}", checked.diags);
    let opts = RunOptions {
        oracle: true,
        ..RunOptions::default()
    };
    let out = run_main(&checked, &opts).unwrap_or_else(|err| panic!("{err}\n{src}"));
    let mut want = String::new();
    for (a, b) in INPUTS {
        for _ in FRAMES {
            let line = e
                .eval(a, b)
                .map_or_else(|| "aborted".into(), |v| v.to_string());
            want.push_str(&line);
            want.push('\n');
        }
    }
    assert_eq!(out.stdout, want, "{src}");
}

#[test]
fn the_right_side_can_abort() {
    let boxed = |e: E| Box::new(e);
    runs(&E::And(boxed(E::Lit(true)), boxed(E::Clock)));
    runs(&E::Or(boxed(E::A), boxed(E::Check(boxed(E::B)))));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn an_accepted_bool_value_runs(e in expr()) {
        runs(&e);
    }
}
