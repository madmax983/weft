//! A differential test of the checker for generic functions that give a value
//! of a type parameter to a task (hole hunt round 24).
//!
//! The type argument can hold an `Rc`: by its type, or in a closure. Then a
//! task of a `scope` must stay on its worker, and a branch of a `fork` is an
//! error at the call (W0401).
//!
//! `GENERIC_TASKS_FROM` and `GENERIC_TASKS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the plain callees of each program.
const HEAD: &str = "struct R { k: u64 }
struct P<T> { x: T, n: u64 }
struct F { f: fn() }
enum E<T> { One(T), Two }
fn nop<T>(x: &T) { () }
fn call(f: fn()) { f() }
fn keep(f: fn()) -> fn() { f }
fn id<T>(x: T) -> T { x }
fn of_ref(z: &Rc<R>) -> fn() { || print(z.k) }
fn around(f: fn()) -> fn() { || f() }
";

/// The values that hold the `Rc` of `z`.
const WITH_RC: [&str; 13] = [
    "Rc.new(R { k: 1 })",
    "z",
    "[z]",
    "P { x: z, n: 2 }",
    "E.One(z)",
    "&z",
    "|| print(z.k)",
    "F { f: || print(z.k) }",
    "[|| print(m), || print(z.k)]",
    "of_ref(&z)",
    "around(|| print(z.k))",
    "around(of_ref(&z))",
    "id(|| print(z.k))",
];

/// The values with no `Rc`.
const PLAIN: [&str; 9] = [
    "m",
    "[m]",
    "&m",
    "R { k: 2 }",
    "|| print(m)",
    "F { f: || print(m) }",
    "[|| print(m)]",
    "around(|| print(m))",
    "id(|| print(m))",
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
    /// A new name.
    fn name(&mut self) -> String {
        self.made += 1;
        format!("x{}", self.made)
    }

    /// Code that uses the generic value behind the reference `r`, with
    /// `depth` levels of closures, tasks and callees.
    fn code(&mut self, r: &str, depth: usize) -> String {
        let kind = self.rng.below(if depth == 0 { 5 } else { 13 });
        if kind < 5 {
            return match kind {
                0 => format!("nop({r})"),
                1 => format!("scope {{ s => let t = s.spawn(|| nop({r})); t.join(); () }}"),
                2 => format!("scope {{ s => s.spawn(|| nop({r})); () }}"),
                3 => format!("{{ fork(|| nop({r}), || print(1)); () }}"),
                _ => format!("{{ fork(|| print(1), || nop({r})); () }}"),
            };
        }
        if kind == 5 {
            let f = self.name();
            let body = self.code("x", depth - 1);
            self.items
                .push(format!("fn {f}<T>(x: &T) {{ {body}; () }}\n"));
            return format!("{f}({r})");
        }
        let b = self.code(r, depth - 1);
        let c = self.name();
        match kind {
            6 | 7 => format!("{{ let {c} = || {{ {b} }}; {c}() }}"),
            8 => format!("call(|| {{ {b} }})"),
            9 => format!("scope {{ s => let t = s.spawn(|| {{ {b} }}); t.join(); () }}"),
            10 => format!("{{ let {c} = keep(|| {{ {b} }}); {c}() }}"),
            11 => format!("for i in 0..2 {{ {b} }}"),
            _ => format!("{{ {b}; {} }}", self.code(r, 0)),
        }
    }

    /// A generic function, and its name.
    fn generic(&mut self, depth: usize) -> String {
        let f = self.name();
        let body = match self.rng.below(6) {
            0 | 1 => self.code("&x", depth),
            2 => format!("let p = P {{ x: x, n: 1 }}; {}", self.code("&p.x", depth)),
            3 => format!("let l: Vec<T> = [x]; {}", self.code("&l[0]", depth)),
            4 => "let l: Vec<T> = [x]; l.par_iter().for_each(|q| nop(q))".to_string(),
            _ => format!("{}(x)", self.generic(depth)),
        };
        self.items
            .push(format!("fn {f}<T>(x: T) {{ {body}; () }}\n"));
        f
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let rc = rng.chance(60);
    let value = if rc {
        rng.pick(&WITH_RC)
    } else {
        rng.pick(&PLAIN)
    };
    let inside = rng.chance(20);
    let depth = rng.below(3);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        items: Vec::new(),
    };
    let f = writer.generic(depth);
    let call = if inside {
        format!("call(|| {f}({value}))")
    } else {
        format!("{f}({value})")
    };
    let text = format!(
        "{HEAD}{}fn main() {{ let z = Rc.new(R {{ k: 2 }}); let m = 7; {call} }}\n",
        writer.items.concat()
    );
    let kind = if rc { "with an `Rc`" } else { "plain" };
    (text, kind.to_string())
}

#[test]
fn a_task_of_a_generic_function_keeps_an_rc_on_its_thread() {
    let results = outcomes("GENERIC_TASKS", 1500, program);
    assert_faults("GENERIC_TASKS", &results);
    // A plain value goes to a branch with no error of the thread rules.
    let wrong: Vec<u64> = results
        .iter()
        .filter(|(c, o)| c.kind == "plain" && o.text.contains("W0401"))
        .map(|(c, _)| c.seed)
        .collect();
    assert!(wrong.is_empty(), "false W0401: {wrong:?}");
}
