//! A differential test of the checker for references in `Rc` objects (issue
//! #41).
//!
//! Each program has two handles of one object or of two objects of one type.
//! The object holds lists of numbers and references to numbers. Callees and
//! closures that the test makes put references into the object, change the
//! lists and read the references. A callee gets handles with no word about the
//! references that the caller put there. A read of a reference to a number
//! that is gone must be an error of the checker (W0204, W0301).
//!
//! `RC_REFERENCES_FROM` and `RC_REFERENCES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the fixed functions of each program.
const HEAD: &str = "struct K { refs: Vec<&u64>, one: Option<&u64>, d: Vec<u64>, e: Vec<u64> }
struct H { c: Rc<K> }
fn newk() -> Rc<K> {
  let c = Rc.new(K { refs: Vec.new(), one: None, d: Vec.new(), e: Vec.new() })
  c.d.push(5); c.e.push(6); c
}
fn ap(f: fn(&u64)) { let x = 5; f(&x) }
fn ap2(f: fn(&u64), x: &u64) { f(x) }
fn run(f: fn()) { f() }
";

/// The names that code can use.
#[derive(Clone)]
struct Names {
    /// The handles.
    handles: Vec<String>,
    /// The references to numbers.
    refs: Vec<String>,
}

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

    /// Some statements. A name that they make is not in `names` after them.
    fn body(&mut self, names: &Names, depth: usize) -> String {
        let mut names = names.clone();
        let count = self.rng.pick(&[1, 2, 2, 3]);
        let parts: Vec<String> = (0..count).map(|_| self.stmt(&mut names, depth)).collect();
        parts.join("; ")
    }

    /// A new callee with two handles.
    fn callee(&mut self, depth: usize) -> String {
        let name = self.name("f");
        let (made, first) = if self.rng.chance(30) {
            ("let o = H { c: a }; ", "o.c")
        } else {
            ("", "a")
        };
        let names = Names {
            handles: vec![first.to_string(), "b".to_string()],
            refs: Vec::new(),
        };
        let body = self.body(&names, depth);
        self.items.push(format!(
            "fn {name}(a: Rc<K>, b: Rc<K>) {{ {made}{body} }}\n"
        ));
        name
    }

    /// One of `names`.
    fn one_of(&mut self, names: &[String]) -> String {
        names[self.rng.below(names.len())].clone()
    }

    /// One statement.
    fn stmt(&mut self, names: &mut Names, depth: usize) -> String {
        let h = self.one_of(&names.handles);
        let v = self.rng.pick(&["d", "e"]);
        let next = depth + 1;
        match self.rng.below(if depth > 2 { 15 } else { 24 }) {
            0..=2 => format!("if {h}.refs.len() > 0 {{ print({h}.refs[0]) }}"),
            3 => format!("match {h}.one {{ Some(q) => print(q), None => {{}} }}"),
            4 | 5 => format!("{h}.refs.push(&{h}.{v}[0])"),
            6 => format!("{h}.one = Some(&{h}.{v}[0])"),
            7 | 8 => format!("{h}.{v}.push(1)"),
            9 => format!("{h}.{v} = [4]"),
            10 => format!("{h}.refs = Vec.new()"),
            11 => format!("print({h}.{v}[0])"),
            12 if names.refs.is_empty() => format!("{h}.one = None"),
            12 => format!("{h}.refs.push({})", self.one_of(&names.refs)),
            13 => format!("{h}.{v}[0] = 9"),
            14 => {
                let g = self.name("h");
                names.handles.push(g.clone());
                format!("let {g} = {h}.clone()")
            }
            15..=17 => {
                let (f, other) = (self.callee(next), self.one_of(&names.handles));
                format!("{f}({h}.clone(), {other}.clone())")
            }
            18 => format!("ap(|q| {{ {} }})", self.keep(&h)),
            19 => format!("ap2(|q| {{ {} }}, &{h}.{v}[0])", self.keep(&h)),
            20 => format!("run(|| {{ {} }})", self.body(names, next)),
            21 => {
                let g = self.name("g");
                let body = self.body(names, next);
                let between = self.stmt(names, next);
                format!("let {g} = || {{ {body} }}; {between}; {g}()")
            }
            22 => format!("for i in 0..2 {{ {} }}", self.body(names, next)),
            _ => {
                let q = self.name("q");
                names.refs.push(q.clone());
                format!("let {q} = &{h}.{v}[0]")
            }
        }
    }

    /// The code of a closure with a reference parameter `q`.
    fn keep(&mut self, h: &str) -> String {
        match self.rng.below(3) {
            0 => format!("{h}.refs.push(q)"),
            1 => format!("{h}.one = Some(q)"),
            _ => "print(q)".to_string(),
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
    let names = Names {
        handles: vec!["a".to_string(), "b".to_string()],
        refs: Vec::new(),
    };
    let (kind, second) = if writer.rng.chance(50) {
        ("one object", "a.clone()")
    } else {
        ("two objects", "newk()")
    };
    let (first, last) = (writer.body(&names, 0), writer.body(&names, 0));
    let text = format!(
        "{HEAD}{}fn go() {{\n  let a = newk(); let b = {second}\n  {first}\n  {last}\n}}\n\
         fn main() {{ go() }}\n",
        writer.items.concat()
    );
    (text, kind.to_string())
}

#[test]
fn a_reference_in_an_rc_object_to_a_place_that_is_gone_is_an_error() {
    let results = outcomes("RC_REFERENCES", 8000, program);
    assert_faults("RC_REFERENCES", &results);
}
