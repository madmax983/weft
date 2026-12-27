//! A differential test of the checker for structs with a reference into
//! themselves (`r: &u64 in self.b[]`).
//!
//! The reference is in a parameter of a function, of a closure or of a clause,
//! in a field, in an element of a list, in a `Box` or in an `Rc` object. A
//! read of it after a change of the buffer, or before it has a value, must be
//! an error of the checker if the oracle finds it.
//!
//! `SELF_REFS_FROM` and `SELF_REFS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effects and the fixed functions of each program.
const HEAD: &str = r"struct P: !Move { b: Vec<u64>, r: &u64 in self.b[] }
struct W: !Move { i: P, k: u64 }
effect E { fn op() }
effect G { fn give(x: &P) }
fn mk() -> P { P { b: [1, 2] } }
fn mw() -> W { W { i: P { b: [3] }, k: 1 } }
fn run(g: fn()) { g() }
fn read(p: &P) { print(p.r) }
fn length(p: &P) { print(p.b.len()) }
fn set(p: &P) / mut(p) { p.r = &p.b[0] }
fn clear(p: &P) / mut(p.b) { p.b.clear() }
fn pass(g: fn(&P), p: &P) { g(p) }
fn first(p: &P) -> &u64 in p.b[] { p.r }
";

/// The names in scope.
#[derive(Clone, Default)]
struct Scope {
    /// The places of type `P`.
    structs: Vec<String>,
    /// The references that came out of a struct.
    refs: Vec<String>,
    /// The effects that a clause handles.
    effects: Vec<char>,
    /// The code is in a function or a closure with no `async` in its row.
    no_tasks: bool,
}

/// The writer of the statements.
struct Writer<'a> {
    rng: &'a mut Rng,
    /// The number of names made.
    made: usize,
    /// The functions that the statements call.
    fns: Vec<String>,
}

/// The reference to the struct at `place`: a name that starts with `q` is one.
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

    /// A change of the struct at `p`. Some changes set the reference again.
    fn change(&mut self, p: &str) -> String {
        let first = self
            .rng
            .pick(&[
                ".b.clear()",
                ".b.clear()\n@.b.push(8)",
                ".b.push(3)",
                ".b = [7]",
                ".b[0] = 5",
            ])
            .replace('@', p);
        let again = if self.rng.chance(35) && !first.ends_with("clear()") {
            format!("\n{p}.r = &{p}.b[0]")
        } else {
            String::new()
        };
        format!("{p}{first}{again}")
    }

    /// A call of a fixed function, or a new reference to the struct.
    fn call(&mut self, p: &str, sc: &mut Scope) -> String {
        let r = reference(p);
        match self.rng.below(9) {
            0 => format!("read({r})"),
            1 => format!("set({r})"),
            2 => format!("length({r})"),
            3 => format!("clear({r})"),
            4 => format!("pass(read, {r})"),
            5 => format!("print(first({r}))"),
            _ => {
                let q = self.name("q");
                sc.structs.push(q.clone());
                format!("let {q} = {r}")
            }
        }
    }

    /// The statements of a block at `depth`.
    fn block(&mut self, depth: usize, sc: &Scope) -> String {
        let mut sc = sc.clone();
        let n = 1 + self.rng.below(3);
        (0..n)
            .map(|_| self.stmt(depth, &mut sc))
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// The body of a function or a closure that knows the structs `structs`.
    fn body(&mut self, depth: usize, structs: Vec<String>) -> String {
        let sc = Scope {
            structs,
            no_tasks: true,
            ..Scope::default()
        };
        self.block(depth, &sc)
    }

    /// A call of a new function that gets the struct at `p`: as a reference,
    /// in an `Option` or in a tuple.
    fn function(&mut self, depth: usize, p: &str) -> String {
        let (f, r) = (self.name("f"), reference(p));
        let (ty, open, close, arg, name) = match self.rng.below(4) {
            0 | 1 => ("&P", "", "", r, "qx"),
            2 => (
                "Option<&P>",
                "match qx { Some(qz) => { ",
                " }, None => () }",
                format!("Some({r})"),
                "qz",
            ),
            _ => (
                "(&P, u64)",
                "let (qz, n) = qx\n",
                "",
                format!("({r}, 1)"),
                "qz",
            ),
        };
        let body = self.body(depth + 1, vec![name.to_string()]);
        self.fns.push(format!(
            "fn {f}(qx: {ty}) / mut(qx) {{ {open}{body}{close} }}\n"
        ));
        format!("{f}({arg})")
    }

    /// A handler, with operations in its body.
    fn handle(&mut self, depth: usize, sc: &Scope) -> String {
        let (mut clause, mut body) = (sc.clone(), sc.clone());
        let (head, call) = if self.rng.chance(50) {
            body.effects.push('E');
            ("handle E { fn op()".to_string(), "op()".to_string())
        } else {
            let q = self.name("q");
            clause.structs.push(q.clone());
            body.effects.push('G');
            let r = reference(&self.rng.pick(&sc.structs));
            // An operation gets a `&P`, not a handle.
            let call = if r.contains("&h") {
                String::new()
            } else {
                format!("give({r})")
            };
            (format!("handle G {{ fn give({q})"), call)
        };
        let before = self.block(depth + 1, &clause);
        let after = self.block(depth + 1, &clause);
        let code = match self.rng.below(4) {
            0 => format!("{before}\nresume(())"),
            1 => format!("resume(())\n{after}"),
            2 => format!("{before}\nresume(())\n{after}"),
            _ => before,
        };
        let (a, b) = (self.block(depth + 1, &body), self.block(depth + 1, &body));
        format!("{head} {{ {code} }} }} in {{ {a}\n{call}\n{b} }}")
    }

    /// A statement at `depth`.
    fn stmt(&mut self, depth: usize, sc: &mut Scope) -> String {
        let p = self.rng.pick(&sc.structs);
        // A name that starts with `h` is a `Box` or an `Rc`, not a `P`.
        let direct = !p.starts_with('h');
        let read = format!("print({p}.r)");
        match self.rng.below(100) {
            0..=12 => read,
            13..=23 => format!("{p}.r = &{p}.b[0]"),
            24..=36 => self.change(&p),
            37..=52 if direct => self.call(&p, sc),
            53..=58 => {
                let k = self.name("k");
                sc.refs.push(k.clone());
                format!("let {k} = {p}.r")
            }
            59..=63 if !sc.refs.is_empty() => format!("print({})", self.rng.pick(&sc.refs)),
            _ if depth >= 3 => read,
            64..=71 => format!("run(|| {{ {} }})", self.block(depth + 1, sc)),
            72..=75 => {
                let n = 1 + self.rng.below(2);
                format!("for i in 0..{n} {{ {} }}", self.block(depth + 1, sc))
            }
            76..=79 => {
                let (a, b) = (self.block(depth + 1, sc), self.block(depth + 1, sc));
                format!("if {p}.b.len() == 2 {{ {a} }} else {{ {b} }}")
            }
            80..=86 if direct && self.made < 40 => self.function(depth, &p),
            87..=90 if direct => {
                let (f, q) = (self.name("g"), self.name("q"));
                let body = self.body(depth + 1, vec![q.clone()]);
                format!("let {f} = |{q}: &P| {{ {body} }}\n{f}({})", reference(&p))
            }
            91..=94 if direct && sc.effects.contains(&'G') => format!("give({})", reference(&p)),
            91..=94 if sc.effects.contains(&'E') => "op()".to_string(),
            91..=94 => self.handle(depth, sc),
            95.. if !sc.no_tasks => {
                let mut inner = sc.clone();
                inner.effects.clear();
                inner.refs.clear();
                let (a, b) = (self.block(depth + 1, &inner), self.block(depth + 1, &inner));
                format!("scope {{ s => s.spawn(|| {{ {a}\nprint(0) }})\n{b}\nprint(1) }}")
            }
            _ => read,
        }
    }

    /// The `let` of a new struct, and calls that get what owns it.
    fn owner(&mut self, sc: &mut Scope, calls: &mut Vec<String>) -> String {
        let kind = self.rng.below(7);
        let v = self.name(if kind > 4 { "h" } else { "v" });
        let (init, place, param) = match kind {
            0 | 1 => ("mk()", v.clone(), None),
            2 => ("mw()", format!("{v}.i"), Some(("&W", "qx.i"))),
            3 => ("[mk()]", format!("{v}[0]"), Some(("&Vec<P>", "qx[0]"))),
            4 => (
                "[mk(), mk()]",
                format!("{v}[0]"),
                Some(("&Vec<P>", "qx[1]")),
            ),
            5 => ("Box.new(mk())", v.clone(), Some(("&Box<P>", "hx"))),
            _ => ("Rc.new(mk())", v.clone(), Some(("Rc<P>", "hx"))),
        };
        let mut out = format!("let {v} = {init}");
        if self.rng.chance(85) {
            out = format!("{out}\n{place}.r = &{place}.b[0]");
        }
        sc.structs.push(place);
        let mut arg = format!("&{v}");
        if kind == 6 {
            arg = self.name("h");
            out = format!("{out}\nlet {arg} = Rc.clone(&{v})");
        }
        if let Some((ty, inner)) = param {
            let f = self.name("f");
            let body = self.body(1, vec![inner.to_string()]);
            let x = if inner.starts_with('h') { "hx" } else { "qx" };
            let row = if kind == 6 { "P" } else { x };
            self.fns
                .push(format!("fn {f}({x}: {ty}) / mut({row}) {{ {body} }}\n"));
            calls.push(format!("{f}({arg})"));
        }
        out
    }
}

/// The program of `seed`, and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
        fns: Vec::new(),
    };
    let (mut sc, mut calls) = (Scope::default(), Vec::new());
    let owners = 1 + writer.rng.below(2);
    let mut body: Vec<String> = (0..owners)
        .map(|_| writer.owner(&mut sc, &mut calls))
        .collect();
    for _ in 0..2 + writer.rng.below(4) {
        if !calls.is_empty() && writer.rng.chance(25) {
            body.extend(calls.pop());
        } else {
            body.push(writer.stmt(0, &mut sc));
        }
    }
    let kind = format!("{} functions", writer.fns.len().min(3));
    let src = format!(
        "{HEAD}{}fn main() {{\n{}\n}}\n",
        writer.fns.concat(),
        body.join("\n")
    );
    (src, kind)
}

#[test]
fn a_read_of_a_self_reference_with_no_live_target_is_an_error() {
    let results = outcomes("SELF_REFS", 8000, program);
    assert_faults("SELF_REFS", &results);
}
