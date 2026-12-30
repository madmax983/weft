//! A differential test of the checker for references that functions store
//! into their own parameters (hole hunt round 19).
//!
//! Each program has two values with lists of numbers and references to
//! numbers. A function gets a value behind a reference, in a list, in a field
//! or as an `Rc` handle. Functions, closures and handler clauses that the test
//! makes store references to places of a value into the same value, change the
//! lists and read the references. A read of a reference to a number that is
//! gone must be an error of the checker.
//!
//! `SELF_REFERENCES_FROM` and `SELF_REFERENCES_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types and the fixed functions of each program.
const HEAD: &str = "struct K { refs: Vec<&u64>, one: Option<&u64>, d: Vec<u64>, e: Vec<u64> }
struct B { k: K, x: u64 }
effect N { fn n(k: u64) }
fn mk() -> K { K { refs: Vec.new(), one: None, d: [5], e: [6] } }
fn newk() -> Rc<K> { let c = Rc.new(mk()); c }
fn run(f: fn()) { f() }
fn twice(f: fn()) { f(); f() }
";

/// How a function gets a value.
struct Kind {
    /// The name, for the counts.
    name: &'static str,
    /// The type of the parameter.
    param: &'static str,
    /// The code that makes the value of a local.
    make: &'static str,
    /// The path from the value to the struct `K`.
    path: &'static str,
}

/// The kinds of the values.
const KINDS: [Kind; 4] = [
    Kind {
        name: "reference",
        param: "&K",
        make: "mk()",
        path: "",
    },
    Kind {
        name: "rc object",
        param: "Rc<K>",
        make: "newk()",
        path: "",
    },
    Kind {
        name: "list",
        param: "&Vec<K>",
        make: "[mk()]",
        path: "[0]",
    },
    Kind {
        name: "field",
        param: "&B",
        make: "B { k: mk(), x: 1 }",
        path: ".k",
    },
];

/// Where a statement is.
#[derive(Clone, Copy)]
struct Place<'a> {
    /// The names of the values.
    names: &'a [&'a str],
    /// Whether the names are locals of `go`, not parameters.
    local: bool,
    /// Whether the code can perform the operation of `N`.
    performs: bool,
    /// The depth of the calls and the blocks.
    depth: usize,
}

impl Place<'_> {
    /// The same place, one block deeper.
    const fn deeper(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }
}

/// Makes the parts of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The kind of the values.
    kind: &'static Kind,
    /// Whether the functions have the effect `N`.
    effect: bool,
    /// The number of the last new name.
    made: usize,
    /// The functions.
    items: Vec<String>,
}

impl Writer<'_> {
    /// A new name with the prefix `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.made += 1;
        format!("{prefix}{}", self.made)
    }

    /// Whether the values are `Rc` handles.
    fn is_rc(&self) -> bool {
        self.kind.param.starts_with("Rc")
    }

    /// The effect row of a function with the parameters `names`.
    fn row(&self, names: &[&str]) -> String {
        if !self.effect {
            String::new()
        } else if self.is_rc() {
            " / N, mut(K)".to_string()
        } else {
            let muts: Vec<String> = names.iter().map(|n| format!("mut({n})")).collect();
            format!(" / N, {}", muts.join(", "))
        }
    }

    /// The argument for the value `name`.
    fn give(&self, name: &str, at: Place) -> String {
        if self.is_rc() {
            format!("{name}.clone()")
        } else if at.local {
            format!("&{name}")
        } else {
            name.to_string()
        }
    }

    /// Some statements.
    fn body(&mut self, at: Place) -> String {
        let count = self.rng.pick(&[1, 2, 2, 3]);
        let parts: Vec<String> = (0..count).map(|_| self.stmt(at)).collect();
        parts.join("; ")
    }

    /// The body of a new function with the parameters `names`.
    fn item_body(&mut self, names: &[&str], depth: usize) -> String {
        self.body(Place {
            names,
            local: false,
            performs: self.effect,
            depth,
        })
    }

    /// A call of a new function with one or two values.
    fn call(&mut self, name: &str, at: Place) -> String {
        let other = self.rng.pick(at.names);
        // Two exclusive references to one value are an error of their own.
        let two = self.rng.chance(40) && (self.is_rc() || other != name);
        let f = self.name("f");
        let (names, params, args) = if two {
            (
                &["a", "b"][..],
                format!("a: {0}, b: {0}", self.kind.param),
                format!("{}, {}", self.give(name, at), self.give(other, at)),
            )
        } else {
            (
                &["a"][..],
                format!("a: {}", self.kind.param),
                self.give(name, at),
            )
        };
        let body = self.item_body(names, at.depth + 1);
        let row = self.row(names);
        self.items
            .push(format!("fn {f}({params}){row} {{ {body} }}\n"));
        format!("{f}({args})")
    }

    /// A call of a new function that also runs a closure.
    fn call_with_closure(&mut self, name: &str, at: Place) -> String {
        let f = self.name("w");
        let before = self.item_body(&["a"], at.depth + 1);
        let after = self.item_body(&["a"], at.depth + 1);
        let (param, row) = (self.kind.param, self.row(&["a"]));
        self.items.push(format!(
            "fn {f}(a: {param}, f: fn()){row} {{ {before}; f(); {after} }}\n"
        ));
        let body = self.body(at.deeper());
        format!("{f}({}, || {{ {body} }})", self.give(name, at))
    }

    /// One statement.
    fn stmt(&mut self, at: Place) -> String {
        let name = self.rng.pick(at.names);
        let h = format!("{name}{}", self.kind.path);
        let v = self.rng.pick(&["d", "e"]);
        match self.rng.below(if at.depth > 2 { 14 } else { 24 }) {
            0 | 1 => format!("if {h}.refs.len() > 0 {{ print({h}.refs[0]) }}"),
            2 => format!("match {h}.one {{ Some(q) => print(q), None => {{}} }}"),
            3 | 4 => format!("{h}.refs.push(&{h}.{v}[0])"),
            5 | 6 => format!("{h}.one = Some(&{h}.{v}[0])"),
            7 | 8 => format!("{h}.{v}.push(1)"),
            9 => format!("{h}.{v} = [4]"),
            10 if self.rng.chance(50) => format!("{h}.refs = Vec.new()"),
            10 => format!("{h}.one = None"),
            11 => format!("print({h}.{v}[0])"),
            12 => format!("{h}.{v}[0] = 9"),
            13 if at.performs => "N.n(1)".to_string(),
            13 => format!("{h}.refs.clear()"),
            14..=18 => self.call(name, at),
            19 => {
                let f = self.rng.pick(&["run", "twice"]);
                format!("{f}(|| {{ {} }})", self.body(at.deeper()))
            }
            20 => {
                let g = self.name("g");
                let body = self.body(at.deeper());
                let between = self.stmt(at.deeper());
                format!("let {g} = || {{ {body} }}; {between}; {g}()")
            }
            21 => format!("for i in 0..2 {{ {} }}", self.body(at.deeper())),
            22 => {
                let least = self.rng.pick(&[0, 3]);
                let body = self.body(at.deeper());
                format!("if {h}.d.len() > {least} {{ {body} }}")
            }
            _ => self.call_with_closure(name, at),
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let kind = &KINDS[rng.pick(&[0, 0, 1, 2, 3])];
    let effect = rng.chance(35);
    let same = kind.param.starts_with("Rc") && rng.chance(40);
    let mut writer = Writer {
        rng: &mut rng,
        kind,
        effect,
        made: 0,
        items: Vec::new(),
    };
    let at = Place {
        names: &["a", "b"],
        local: true,
        performs: false,
        depth: 0,
    };
    let (mut first, mut last) = (writer.body(at), writer.body(at));
    if effect {
        let code = writer.body(at.deeper());
        let clause = if writer.rng.chance(50) {
            format!("{code}; resume(())")
        } else {
            format!("resume(()); {code}")
        };
        first = format!("handle N {{ fn n(k) {{ {clause} }} }} in {{ {first} }}");
        last = format!("handle N {{ fn n(k) {{ resume(()) }} }} in {{ {last} }}");
    }
    // A clause can call a function that performs `N` too.
    let start = if effect {
        "handle N { fn n(k) { resume(()) } } in { go() }"
    } else {
        "go()"
    };
    let make = kind.make;
    let second = if same { "a.clone()" } else { make };
    let text = format!(
        "{HEAD}{}fn go() {{\n  let a = {make}; let b = {second}\n  {first}\n  {last}\n}}\n\
         fn main() {{ {start} }}\n",
        writer.items.concat()
    );
    (text, kind.name.to_string())
}

#[test]
fn a_reference_into_its_own_value_to_a_place_that_is_gone_is_an_error() {
    let results = outcomes("SELF_REFERENCES", 8000, program);
    assert_faults("SELF_REFERENCES", &results);
}
