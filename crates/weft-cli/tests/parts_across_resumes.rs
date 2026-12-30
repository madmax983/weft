//! A differential test of the checker for references in parts of locals that
//! live across a `multi` operation of a callee (hole hunt round 20).
//!
//! Each program has a handled body, or a function whose caller has the
//! handler. The body puts references into fields, tuples, list elements, `Rc`
//! and `Box` objects, calls functions that wait at a `multi` operation with
//! these parts as arguments, and changes the referents. A later `resume` runs
//! copies of the frames, and each run that reads a freed place must be an
//! error of the checker.
//!
//! `PARTS_ACROSS_RESUMES_FROM` and `PARTS_ACROSS_RESUMES_COUNT` select other
//! seeds (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_faults, outcomes, Rng};

/// The types, the effect and the fixed functions of each program.
const HEAD: &str = "effect C { multi fn pick() -> bool }
struct H<T> { r: T, n: i64 }
struct P { h: H<&i64>, m: i64 }
fn askg<T>(x: T) -> T / C { if pick() { x } else { x } }
fn ask() -> i64 / C { if pick() { 1 } else { 2 } }
fn askr(x: &i64) -> i64 / C { if pick() { x + 0 } else { 2 } }
fn keep(h: &H<&i64>, x: &i64) / C, mut(h.r) { if pick() { h.r = x } }
fn sel(x: &i64, y: &i64) -> &i64 in x.. / C { if pick() { x } else { print(y); x } }
fn runc(f: fn() -> i64 / C) -> i64 / C { f() }
";

/// A local with a reference: its value (`@` is the reference), and the place
/// of the reference below the local.
const SHAPES: [(&str, &str); 8] = [
    ("@", ""),
    ("H { r: @, n: 1 }", ".r"),
    ("(@, 1)", ".0"),
    ("[@]", "[0]"),
    ("P { h: H { r: @, n: 1 }, m: 2 }", ".h.r"),
    ("Rc.new(H { r: @, n: 1 })", ".r"),
    ("[H { r: @, n: 1 }]", "[0].r"),
    ("Box.new(H { r: @, n: 1 })", ".r"),
];

/// The index in [`SHAPES`] of the struct that `keep` takes.
const STRUCT: usize = 1;

/// A local of the program: its name and its shape.
type Holder = (String, usize);

/// The place of the reference in `holder`.
fn place(holder: &Holder) -> String {
    format!("{}{}", holder.0, SHAPES[holder.1].1)
}

/// Makes the statements of one program.
struct Writer<'a> {
    /// The source of random numbers.
    rng: &'a mut Rng,
    /// The number of the last new name.
    made: usize,
}

impl Writer<'_> {
    /// A new name with the prefix `prefix`.
    fn name(&mut self, prefix: &str) -> String {
        self.made += 1;
        format!("{prefix}{}", self.made)
    }

    /// A reference: a part of a local, or into one of the lists.
    fn reference(&mut self, held: &[Holder]) -> String {
        if !held.is_empty() && self.rng.chance(50) {
            return place(&held[self.rng.below(held.len())]);
        }
        self.rng.pick(&["&u[0]", "&v[0]"]).to_string()
    }

    /// A change of one of the lists.
    fn change(&mut self) -> String {
        let list = self.rng.pick(&["u", "v"]);
        let how = self.rng.pick(&["clear()", "clear()", "pop()", "push(3)"]);
        format!("{list}.{how}")
    }

    /// Statements that can add locals to `held`.
    fn body(&mut self, held: &mut Vec<Holder>, depth: usize, count: usize) -> String {
        let parts: Vec<String> = (0..count).map(|_| self.stmt(held, depth)).collect();
        parts.join("\n")
    }

    /// A block of statements with its own locals.
    fn block(&mut self, held: &[Holder], depth: usize) -> String {
        let count = self.rng.pick(&[1, 2, 3]);
        self.body(&mut held.to_vec(), depth + 1, count)
    }

    /// One statement.
    fn stmt(&mut self, held: &mut Vec<Holder>, depth: usize) -> String {
        let kind = self.rng.below(20);
        if held.is_empty() || kind < 3 {
            let shape = self.rng.below(SHAPES.len());
            let value = SHAPES[shape].0.replace('@', &self.reference(held));
            let name = self.name("h");
            held.push((name.clone(), shape));
            return format!("let {name} = {value}");
        }
        let at = self.rng.below(held.len());
        let holder = held[at].clone();
        let part = place(&holder);
        match kind {
            3..=5 => format!("print({part})"),
            6 => format!("{part} = askg({part})"),
            7 => format!("{part} = askg({})", self.reference(held)),
            8 => format!("{part} = {}", self.reference(held)),
            9 => format!("print(askr({}))", self.reference(held)),
            10 => {
                let (a, b) = (self.reference(held), self.reference(held));
                format!("{part} = sel({a}, {b})")
            }
            11 if depth == 0 => format!("if pick() {{ {} }}", self.block(held, depth)),
            12 if holder.1 == STRUCT => {
                format!("keep(&{}, {})", holder.0, self.reference(held))
            }
            13 => {
                let (a, b) = (self.reference(held), self.reference(held));
                format!("{part} = if pick() {{ {a} }} else {{ {b} }}")
            }
            14 => format!("print(runc(|| {{ print({part}); ask() }}))"),
            15 => {
                let run = self.name("c");
                format!("let {run} = || print({part}); print(ask()); {run}()")
            }
            16 => {
                let name = self.name("g");
                held.remove(at);
                held.push((name.clone(), holder.1));
                format!("let {name} = askg({})", holder.0)
            }
            17 if depth == 0 => {
                format!("for i in 0..2 {{ {} }}", self.block(held, depth))
            }
            11 | 12 | 17 => "print(ask())".to_string(),
            _ => self.change(),
        }
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut writer = Writer {
        rng: &mut rng,
        made: 0,
    };
    let count = writer.rng.pick(&[5, 6, 7, 8]);
    let body = writer.body(&mut Vec::new(), 0, count);
    let between = writer.change();
    let clause = writer.rng.pick(&[
        "resume(true); resume(false)",
        "resume(true); resume(false)",
        "resume(false); resume(true)",
        "resume(true); @; resume(false)",
    ]);
    let clause = clause.replace('@', &between);
    let lists = "let u = [8]\nlet v = [7]";
    let (kind, work, call) = match writer.rng.below(4) {
        0 | 1 => ("a handled body", String::new(), body),
        2 => (
            "a function with its own lists",
            format!("fn work() / C {{\n{lists}\n{body}\n}}\n"),
            "work()".to_string(),
        ),
        _ => (
            "a function with reference parameters",
            format!("fn work(u: &Vec<i64>, v: &Vec<i64>) / C, mut(u), mut(v) {{\n{body}\n}}\n"),
            format!("work(&u, &v)\n{}", writer.change()),
        ),
    };
    let text = format!(
        "{HEAD}{work}fn main() {{\n{lists}\nhandle C {{ fn pick() {{ {clause} }} }} in \
         {{\n{call}\n}}\nprint(u.len() + v.len())\n}}\n"
    );
    (text, kind.to_string())
}

#[test]
fn a_reference_in_a_part_that_a_second_resume_reads_is_an_error() {
    let results = outcomes("PARTS_ACROSS_RESUMES", 8000, program);
    assert_faults("PARTS_ACROSS_RESUMES", &results);
}
