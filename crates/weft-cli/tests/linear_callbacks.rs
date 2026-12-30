//! A differential test of the checker for linear values in closures that
//! callees run.
//!
//! Each program gives a closure that consumes a linear value with no
//! `on abort` to a callee that the test makes (`fn h(f: fn()) { may(1); f()
//! }`). The callee runs the closure in a branch, a `scope`, a `handle`, a
//! time limit, a closure or another callee, and it can abort before or after
//! the run. A value that the unwinder cannot finish (W0602), and a value that
//! no code consumes (W0601), must be an error of the checker.
//!
//! `LINEAR_CALLBACKS_FROM` and `LINEAR_CALLBACKS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effects and the fixed functions of each program.
const HEAD: &str = r#"linear struct Lk { id: u64 }
effect N { fn n(k: u64) -> u64 }
effect M { fn m(k: u64) -> u64 }
fn done(l: Lk) { let Lk(i) = l; print(i) }
fn may(k: u64) / fail { if k == 1 { fail("x") } }
"#;

/// Code that can abort, wait or perform.
const ACTS: [&str; 8] = [
    "print(1)",
    "print(1)",
    "may(0)",
    "may(1)",
    "print(n(1))",
    "print(n(1))",
    "print(m(1))",
    "sleep(2.ms)",
];

/// The clauses of `n` and `m`. Not each one resumes.
const CLAUSES: [&str; 6] = [
    "resume(1)",
    "resume(1)",
    "resume(1)",
    "print(5)",
    "if c { resume(1) }",
    "may(1); resume(1)",
];

/// Makes the parts of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The number of the last new name.
    made: usize,
    /// The callees.
    items: Vec<String>,
}

impl Writer<'_> {
    /// A new name with the prefix `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.made += 1;
        format!("{prefix}{}", self.made)
    }

    /// No code, or one act with `; ` after it.
    fn acts(&mut self) -> String {
        if self.rng.chance(35) {
            format!("{}; ", self.rng.pick(&ACTS))
        } else {
            String::new()
        }
    }

    /// Code that uses the function value `f`, with acts before and after it.
    fn body(&mut self, f: &str, depth: usize) -> String {
        let before = self.acts();
        let used = self.used(f, depth);
        let after = if self.rng.chance(35) {
            format!("; {}", self.rng.pick(&ACTS))
        } else {
            String::new()
        };
        format!("{before}{used}{after}")
    }

    /// A new callee that uses its parameter one time.
    fn callee(&mut self, depth: usize) -> String {
        let name = self.name("h");
        let c = self.rng.chance(50);
        let body = self.body("f", depth);
        self.items
            .push(format!("fn {name}(f: fn()) {{ let c = {c}; {body} }}\n"));
        name
    }

    /// Code that uses the function value `f` one time, on most paths.
    fn used(&mut self, f: &str, depth: usize) -> String {
        let kind = self.rng.below(if depth > 2 { 4 } else { 17 });
        let next = depth + 1;
        match kind {
            0..=2 => format!("{f}()"),
            3 => {
                let act = self.acts();
                if self.rng.chance(35) {
                    format!("if c {{ {act}{f}() }}")
                } else {
                    format!("if c {{ {f}() }} else {{ {act}{f}() }}")
                }
            }
            4 => format!("scope {{ s => {} }}", self.body(f, next)),
            5 | 6 => {
                let clause = self.rng.pick(&CLAUSES);
                let head = self.rng.pick(&["N { fn n(k)", "M { fn m(k)"]);
                let body = self.body(f, next);
                format!("handle {head} {{ {clause} }} }} in {{ {body} }}")
            }
            7 => {
                let body = self.body(f, next);
                format!("handle Fail {{ fn fail(m) {{ print(3) }} }} in {{ {body} }}")
            }
            8 => {
                let (g, body) = (self.name("g"), self.body(f, next));
                let act = self.acts();
                format!("let {g} = || {{ {body} }}; {act}{g}()")
            }
            9 | 10 => format!("{}({f})", self.callee(next)),
            11 => {
                let (h, body) = (self.callee(next), self.body(f, next));
                format!("{h}(|| {{ {body} }})")
            }
            12 => {
                let g = self.name("g");
                let body = self.body(&g, next);
                format!("let {g} = {f}; {body}")
            }
            13 => {
                let limit = self.rng.pick(&["1.ms", "9.ms"]);
                format!("with_timeout({limit}, || {{ {} }})", self.body(f, next))
            }
            14 => {
                let (g, p) = (self.name("g"), self.name("p"));
                let (body, act) = (self.body(&p, next), self.acts());
                format!("let {g} = |{p}: fn()| {{ {body} }}; {act}{g}({f})")
            }
            15 => {
                let (a, b) = (self.used(f, next), self.used(f, next));
                format!("if c {{ {a} }} else {{ {b} }}")
            }
            _ => {
                let (h, g, act) = (self.name("b"), self.name("g"), self.acts());
                self.items
                    .push(format!("fn {h}(f: fn(), c: bool) -> fn() {{ {act}f }}\n"));
                let body = self.body(&g, next);
                format!("let {g} = {h}({f}, c); {body}")
            }
        }
    }

    /// A linear value and a closure that consumes it.
    fn site(&mut self) -> String {
        let t = self.name("t");
        let made = format!("let {t} = Lk {{ id: 1 }}; ");
        let before = if self.rng.chance(20) {
            self.acts()
        } else {
            String::new()
        };
        let closure = format!("|| {{ {before}done({t}) }}");
        if self.rng.chance(70) {
            let h = self.callee(1);
            format!("{made}{h}({closure})")
        } else {
            let g = self.name("g");
            let body = self.body(&g, 2);
            format!("{made}let {g} = {closure}; {body}")
        }
    }

    /// The code `site`, maybe in a handler, a time limit or a `scope`.
    fn around(&mut self, site: &str) -> String {
        match self.rng.below(10) {
            0..=2 => site.to_string(),
            3 | 4 => format!("handle Fail {{ fn fail(m) {{ print(3) }} }} in {{ {site} }}"),
            5..=7 => {
                let clause = self.rng.pick(&CLAUSES);
                format!("handle N {{ fn n(k) {{ {clause} }} }} in {{ {site} }}")
            }
            8 => format!("with_timeout(1.ms, || {{ {site} }})"),
            _ => format!("scope {{ s => {site} }}"),
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        items: Vec::new(),
    };
    let sites = 1 + writer.rng.below(2);
    let body: Vec<String> = (0..sites)
        .map(|_| {
            let site = writer.site();
            writer.around(&site)
        })
        .collect();
    let calls: Vec<String> = ["true", "false"]
        .iter()
        .map(|c| {
            format!(
                "handle Fail {{ fn fail(m) {{ print(9) }} }} in {{ \
                 handle M {{ fn m(k) {{ resume(4) }} }} in {{ \
                 handle N {{ fn n(k) {{ resume(4) }} }} in {{ go({c}) }} }} }}"
            )
        })
        .collect();
    let kind = format!("{} functions", writer.items.len().min(3));
    let text = format!(
        "{HEAD}{}fn go(c: bool) {{\n{}\n}}\nfn main() {{\n{}\n}}\n",
        writer.items.concat(),
        body.join("\n"),
        calls.join("\n")
    );
    (text, kind)
}

#[test]
fn a_linear_value_that_a_callee_loses_is_an_error() {
    let results = outcomes("LINEAR_CALLBACKS", 8000, program);
    assert_faults("LINEAR_CALLBACKS", &results);
}
