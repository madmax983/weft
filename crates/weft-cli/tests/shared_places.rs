//! A differential test of the checker for places that a function or a closure
//! sees as separate and that are one place at a caller.
//!
//! The parameter of a closure and a value that it captures are the same value
//! (`f(&v)`, where `f` captures `v`), or a helper gets one value for two of its
//! parameters (`helper(f, &v, &v)`). The code changes one of the two while a
//! reference into the other one is live, or while a task has it. Such a program
//! must have an error of the checker if the oracle finds the fault.
//!
//! `SHARED_PLACES_FROM` and `SHARED_PLACES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effect and the fixed functions of each program.
const HEAD: &str = r"effect G { fn give(x: &u64) }
struct S { a: u64, b: u64 }
fn run(f: fn() / async) / async { f() }
fn twice(f: fn() / async) / async { f()
f() }
fn both(f: fn(), g: fn()) / async { scope { s => s.spawn(f)
g() } }
fn call<A>(f: fn(A) / async, a: A) / async { f(a) }
fn num(f: fn(&u64) / async, x: &u64) / async { f(x) }
fn nums(f: fn(&u64, &u64) / async, x: &u64, y: &u64) / async { f(x, y) }
fn list(f: fn(&Vec<u64>) / async, x: &Vec<u64>) / async { f(x) }
fn pair(f: fn(&Vec<u64>, &u64) / async, x: &Vec<u64>, y: &u64) / async { f(x, y) }
fn pair_of<A, B>(f: fn(A, B) / async, x: A, y: B) / async { f(x, y) }
fn pairs(f: fn(&Vec<u64>, &u64) / async, x: &Vec<u64>, y: &u64) / async { pair(f, x, y)
pair_of(f, x, y) }
fn pair_in(f: fn(&Vec<u64>, &u64) / async, x: &Vec<u64>, y: &u64) / async { run(|| { f(x, y) }) }
fn in_turn<A, B>(f: fn(A) / async, g: fn(B) / async, x: A, y: B) / async { f(x)
g(y) }
fn then<B>(f: fn(&Vec<u64>) / async, x: &Vec<u64>, y: B, g: fn(B) / async) / async { f(x)
g(y) }
fn and_read(f: fn(&Vec<u64>) / async, x: &Vec<u64>, y: &u64) / async { f(x)
print(y) }
fn add(x: &u64) / mut(x) { x += 1 }
fn show(x: &u64) { print(x) }
fn empty_and_read(a: &Vec<u64>, b: &u64) / mut(a) { a.clear()
print(b) }
fn renew(a: &Vec<u64>) / mut(a) { a.clear()
a.push(7) }
fn first(a: &Vec<u64>) -> &u64 in a[] { &a[0] }
fn emptier(x: &Vec<u64>) -> fn(&Vec<u64>) { |z: &Vec<u64>| { empty_and_read(z, &x[0]) } }
fn racer(x: &u64, y: &u64) -> fn() / async { || { scope { s => s.spawn(|| { print(x) })
y += 1 } } }
fn racer_of(x: &u64) -> fn(&u64) / async { |z: &u64| { scope { s => s.spawn(|| { print(x) })
z += 1 } } }
";

/// The deepest block that makes a new block.
const DEEP: usize = 4;

/// The names in scope.
#[derive(Clone, Default)]
struct Scope {
    /// The places of numbers.
    nums: Vec<String>,
    /// The places of lists.
    lists: Vec<String>,
    /// The function values that take a number.
    num_fns: Vec<String>,
    /// The function values that take a list.
    list_fns: Vec<String>,
    /// The code can start tasks.
    tasks: bool,
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// Most statements use lists.
    with_lists: bool,
}

/// A reference to the place `place`: a name that starts with `q` is one.
fn reference(place: &str) -> String {
    if place.starts_with('q') && !place.contains(['.', '[']) {
        place.to_string()
    } else {
        format!("&{place}")
    }
}

impl Writer<'_> {
    /// A new name that starts with `stem`.
    fn name(&mut self, stem: &str) -> String {
        self.made += 1;
        format!("{stem}{}", self.made)
    }

    /// One of `all`. The last names come more often.
    fn late(&mut self, all: &[String]) -> String {
        let mut k = all.len() - 1;
        if self.rng.chance(40) {
            return self.rng.pick(all);
        }
        while k > 0 && self.rng.chance(60) {
            k -= 1;
        }
        all[k].clone()
    }

    /// A place of a number.
    fn num(&mut self, sc: &Scope) -> String {
        if sc.nums.is_empty() {
            format!("{}[0]", self.late(&sc.lists))
        } else {
            self.late(&sc.nums)
        }
    }

    /// A reference to a number.
    fn num_ref(&mut self, sc: &Scope) -> String {
        reference(&self.num(sc))
    }

    /// A reference to a list.
    fn list_ref(&mut self, sc: &Scope) -> String {
        reference(&self.late(&sc.lists))
    }

    /// The statements of a block at `depth`. With no `tasks`, the code of the
    /// block starts no task.
    fn block(&mut self, depth: usize, sc: &Scope, tasks: bool) -> String {
        let mut sc = sc.clone();
        sc.tasks &= tasks;
        let n = 1 + self.rng.below(if depth < 2 { 3 } else { 2 });
        (0..n)
            .map(|_| self.stmt(depth, &mut sc))
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// The scope of a closure with the parameters `nums` and `lists`: it
    /// captures some places of `sc`.
    fn inner(&mut self, sc: &Scope, nums: &[&String], lists: &[&String]) -> Scope {
        let mut out = Scope {
            lists: sc.lists.clone(),
            tasks: sc.tasks,
            ..Scope::default()
        };
        for _ in 0..self.rng.below(3) {
            if !sc.nums.is_empty() {
                out.nums.push(self.rng.pick(&sc.nums));
            }
        }
        out.nums.extend(nums.iter().map(|x| (*x).clone()));
        out.lists.extend(lists.iter().map(|x| (*x).clone()));
        if self.rng.chance(20) {
            out.num_fns.clone_from(&sc.num_fns);
            out.list_fns.clone_from(&sc.list_fns);
        }
        out
    }

    /// A run of the function value `f` that takes a number.
    fn run_num(&mut self, f: &str, sc: &Scope) -> String {
        let a = self.num_ref(sc);
        match self.rng.below(4) {
            0 => format!("num({f}, {a})"),
            1 => format!("call({f}, {a})"),
            _ => format!("{f}({a})"),
        }
    }

    /// A run of the function value `f` that takes a list.
    fn run_list(&mut self, f: &str, sc: &Scope) -> String {
        let (a, b) = (self.list_ref(sc), self.num_ref(sc));
        match self.rng.below(6) {
            0 => format!("{f}({a})"),
            1 => format!("list({f}, {a})"),
            2 => format!("call({f}, {a})"),
            3 => format!("and_read({f}, {a}, {b})"),
            4 => format!("in_turn({f}, show, {a}, {b})"),
            _ => format!("then({f}, {a}, {b}, show)"),
        }
    }

    /// A statement about a list.
    fn list_stmt(&mut self, sc: &mut Scope) -> String {
        let (v, w) = (self.late(&sc.lists), self.late(&sc.lists));
        match self.rng.below(20) {
            0..=4 => {
                let from = if self.rng.chance(50) {
                    format!("&{w}[0]")
                } else {
                    format!("first({})", reference(&w))
                };
                let q = self.name("q");
                sc.nums.push(q.clone());
                format!("let {q} = {from}")
            }
            5..=7 => {
                let n = if self.rng.chance(50) {
                    format!("&{w}[0]")
                } else {
                    self.num_ref(sc)
                };
                format!("empty_and_read({}, {n})", reference(&v))
            }
            8..=11 => format!("renew({})", reference(&v)),
            12..=13 => format!("{v}.push(1)"),
            14..=15 => format!("print({v}.len())"),
            16..=17 => format!("{v}[0] = 4"),
            // A parameter is a reference: `q = [6]` has the wrong type.
            _ if v.starts_with('q') => format!("renew({v})"),
            _ => format!("{v} = [6]"),
        }
    }

    /// A new closure that takes a list, and a run of it.
    fn list_closure(&mut self, depth: usize, sc: &mut Scope) -> String {
        let v = self.list_ref(sc);
        let (f, z) = (self.name("f"), self.name("q"));
        let kind = self.rng.below(100);
        if kind < 15 {
            let w = self.list_ref(sc);
            sc.list_fns.push(f.clone());
            return format!("let {f} = emptier({v})\n{f}({w})");
        }
        if kind < 45 {
            let y = self.name("q");
            let inner = self.inner(sc, &[&y], &[&z]);
            let body = self.block(depth + 1, &inner, true);
            let helper = self.rng.pick(&["pair", "pair_of", "pairs", "pair_in"]);
            let n = self.num_ref(sc);
            return format!(
                "let {f} = |{z}: &Vec<u64>, {y}: &u64| {{ {body} }}\n{helper}({f}, {v}, {n})"
            );
        }
        let inner = self.inner(sc, &[], &[&z]);
        let body = self.block(depth + 1, &inner, true);
        if kind < 55 {
            return format!(
                "let {f} = |{z}: &Vec<u64>| {{ || {{ {body} }} }}\nlet {f}g = {f}({v})\n{f}g()"
            );
        }
        sc.list_fns.push(f.clone());
        let run = self.run_list(&f, sc);
        format!("let {f} = |{z}: &Vec<u64>| {{ {body} }}\n{run}")
    }

    /// A new closure that takes numbers, and a run of it.
    fn num_closure(&mut self, depth: usize, sc: &mut Scope) -> String {
        let (f, z) = (self.name("f"), self.name("q"));
        let kind = self.rng.below(10);
        if kind < 2 {
            let y = self.name("q");
            let inner = self.inner(sc, &[&z, &y], &[]);
            let body = self.block(depth + 1, &inner, true);
            let (a, b) = (self.num_ref(sc), self.num_ref(sc));
            let run = if self.rng.chance(50) {
                format!("{f}({a}, {b})")
            } else {
                format!("nums({f}, {a}, {b})")
            };
            return format!("let {f} = |{z}: &u64, {y}: &u64| {{ {body} }}\n{run}");
        }
        let inner = self.inner(sc, &[&z], &[]);
        let body = self.block(depth + 1, &inner, true);
        if kind < 4 {
            let (g, a) = (self.name("f"), self.num_ref(sc));
            let run = self
                .rng
                .pick(&["@()", "run(@)", "twice(@)"])
                .replace('@', &g);
            return format!(
                "let {f} = |{z}: &u64| {{ || {{ {body} }} }}\nlet {g} = {f}({a})\n{run}"
            );
        }
        sc.num_fns.push(f.clone());
        let run = self.run_num(&f, sc);
        format!("let {f} = |{z}: &u64| {{ {body} }}\n{run}")
    }

    /// A scope with one task or two tasks.
    fn scope(&mut self, depth: usize, sc: &Scope) -> String {
        let task = self.block(depth + 1, sc, false);
        let rest = self.block(depth + 1, sc, true);
        match self.rng.below(5) {
            0 => {
                let (t, last) = (self.name("t"), self.block(depth + 1, sc, true));
                format!("scope {{ s => let {t} = s.spawn(|| {{ {task} }})\n{rest}\n{t}.join()\n{last} }}")
            }
            1 => {
                let other = self.block(depth + 1, sc, false);
                format!(
                    "scope {{ s => s.spawn(|| {{ {task} }})\ns.spawn(|| {{ {other} }})\n{rest} }}"
                )
            }
            _ => format!("scope {{ s => s.spawn(|| {{ {task} }})\n{rest} }}"),
        }
    }

    /// A statement that starts a task, or that can do so.
    fn task_stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        match self.rng.below(56) {
            0..=15 => self.scope(depth, sc),
            16..=33 => self.num_closure(depth, sc),
            34..=37 if !sc.num_fns.is_empty() => {
                let f = self.late(&sc.num_fns);
                self.run_num(&f, sc)
            }
            34..=42 => {
                let helper = self.rng.pick(&["run", "twice"]);
                let body = self.block(depth + 1, sc, true);
                format!("{helper}(|| {{ {body} }})")
            }
            43..=45 => {
                let a = self.block(depth + 1, sc, false);
                let b = self.block(depth + 1, sc, false);
                format!("both(|| {{ {a} }}, || {{ {b} }})")
            }
            46..=48 => {
                let (f, a) = (self.name("f"), self.num_ref(sc));
                if self.rng.chance(50) {
                    let b = self.num_ref(sc);
                    return format!("let {f} = racer({a}, {b})\n{f}()");
                }
                sc.num_fns.push(f.clone());
                let run = self.run_num(&f, sc);
                format!("let {f} = racer_of({a})\n{run}")
            }
            49..=51 => {
                let z = self.name("q");
                let inner = self.inner(sc, &[&z], &[]);
                let clause = self.block(depth + 1, &inner, true);
                let body = self.block(depth + 1, sc, true);
                let a = self.num_ref(sc);
                let clause = if self.rng.chance(50) {
                    format!("{clause}\nresume(())")
                } else {
                    format!("resume(())\n{clause}")
                };
                format!("handle G {{ fn give({z}) {{ {clause} }} }} in {{ {body}\ngive({a}) }}")
            }
            _ => self.branch(depth, sc),
        }
    }

    /// An `if` or a loop.
    fn branch(&mut self, depth: usize, sc: &Scope) -> String {
        let a = self.block(depth + 1, sc, true);
        if self.rng.chance(50) {
            return format!("for i in 0..2 {{ {a} }}");
        }
        let (n, b) = (self.num(sc), self.block(depth + 1, sc, true));
        format!("if {n} > 1 {{ {a} }} else {{ {b} }}")
    }

    /// One statement at `depth`.
    fn stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        let n = self.num(sc);
        let kind = self.rng.below(100);
        let lists = !sc.lists.is_empty();
        match kind {
            0..=14 => format!("print({n})"),
            15..=29 => format!("{n} += {}", 1 + self.rng.below(9)),
            30..=35 => {
                let f = self.rng.pick(&["add", "show"]);
                format!("{f}({})", reference(&n))
            }
            36..=39 => {
                let q = self.name("q");
                sc.nums.push(q.clone());
                format!("let {q} = {}", reference(&n))
            }
            40..=43 if lists => self.list_stmt(sc),
            44..=59 if lists && self.with_lists => self.list_stmt(sc),
            60..=74 if lists && self.with_lists && depth < DEEP => self.list_closure(depth, sc),
            75..=77 if lists && self.with_lists && !sc.list_fns.is_empty() => {
                let f = self.late(&sc.list_fns);
                self.run_list(&f, sc)
            }
            _ if depth >= DEEP => format!("print({n})"),
            _ if sc.tasks => self.task_stmt(depth, sc),
            _ => self.branch(depth, sc),
        }
    }
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let with_lists = rng.chance(50);
    let mut sc = Scope {
        tasks: !with_lists || rng.chance(30),
        ..Scope::default()
    };
    let locals = 1 + rng.below(2);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        with_lists,
    };
    let mut body = Vec::new();
    for _ in 0..locals {
        let v = writer.name("v");
        let kind = writer.rng.below(10);
        let value = if kind < if with_lists { 7 } else { 2 } {
            sc.nums.push(format!("{v}[0]"));
            sc.lists.push(v.clone());
            "[1, 2]"
        } else if kind < 8 {
            sc.nums.push(v.clone());
            "2"
        } else {
            sc.nums.extend([format!("{v}.a"), format!("{v}.b")]);
            "S { a: 1, b: 2 }"
        };
        body.push(format!("let {v} = {value}"));
    }
    for _ in 0..2 + writer.rng.below(3) {
        body.push(writer.stmt(0, &mut sc));
    }
    let kind = match (with_lists, sc.tasks) {
        (true, true) => "lists and tasks",
        (true, false) => "lists",
        (false, _) => "tasks",
    };
    let src = format!("{HEAD}fn main() {{\n{}\n}}\n", body.join("\n"));
    (src, kind.to_string())
}

#[test]
fn two_places_of_a_function_that_are_one_place_at_a_caller_are_an_error() {
    let results = outcomes("SHARED_PLACES", 8000, program);
    assert_faults("SHARED_PLACES", &results);
}
