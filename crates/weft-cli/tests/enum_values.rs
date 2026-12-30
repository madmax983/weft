//! A generated differential test of the checker for the payloads of enums.
//!
//! Each case has enums that own data (`N`, with an enum in it), enums that
//! hold references and closures (`E`, `Refs`, `Fns`, the last two are lists)
//! and an enum with a linear value (`L`). The statements match on them by
//! value and by reference, and change them in the arms, in closures, in
//! callees, in loops, in clauses and behind an `Rc`.
//!
//! The run and the report are those of `carrier_values.rs`
//! (`differential/seeded.rs`): each program where the oracle finds a fault
//! must have a checker error, and the fact oracle accepts each program that
//! the checker accepts. `ENUM_VALUES_FROM` and `ENUM_VALUES_COUNT` select
//! other seeds, `ENUM_VALUES_FP=1` prints each false positive, and
//! `ENUM_VALUES_GAP=1` prints each body of the proof gap.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{self, Case, Outcome, Rng};
use std::sync::OnceLock;

/// The number of programs.
const COUNT: u64 = 6_000;

const HEAD: &str = r"linear struct Tx { id: u64 }
    on abort = rollback
enum N { One(u64), Many(Vec<u64>), Two(Part, Vec<u64>), Nop }
enum Part { A(Vec<u64>), B(u64) }
enum E { Ref(&u64), Run(fn()), Both(&u64, fn()), All(&Vec<u64>), Node(&N), Non }
enum Refs { More(&u64, Refs), End }
enum Fns { Next(fn(), Fns), Stop }
enum L { Has(Tx), Not }
struct C { n: N, k: u64 }
effect T { fn t(n: u64) }
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn show(x: &u64) { print(x) }
fn give(n: N) { }
fn noop() { }
fn set(h: &Rc<C>) / mut(C.n) { h.n = One(9) }
fn bump(n: &N) / mut(n..) {
    match n {
        Many(x) => x.push(1)
        Two(a, x) => {
            match a { A(q) => q.clear(), B(q) => () }
            x.clear()
        }
        _ => ()
    }
}
fn pick(n: &N) -> Option<&u64 in n..> {
    match n {
        Many(x) => Some(&x[0])
        Two(a, x) => { match a { A(q) => Some(&q[0]), B(q) => None } }
        _ => None
    }
}
fn or<T>(o: Option<T>, d: T) -> T { match o { Some(q) => q, None => d } }
fn first(l: &Refs) -> Option<&u64 in l..> { match l { More(x, r) => Some(x), End => None } }
fn show_all(l: Refs) { match l { More(x, r) => { show(x); show_all(r) }, End => () } }
fn run_all(l: Fns) { match l { Next(f, r) => { f(); run_all(r) }, Stop => () } }
fn look(e: E) {
    match e {
        Ref(x) => show(x)
        Run(f) => f()
        Both(x, f) => { show(x); f() }
        All(v) => print(v.len())
        Node(n) => { match n { Many(x) => print(x.len()), _ => () } }
        Non => ()
    }
}
fn close(l: L) { match l { Has(t) => rollback(t), Not => () } }
";

/// The variables that the statements of a program work on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// Two vectors, a reference and a closure.
    Vecs,
    /// The enums that own data.
    Nodes,
    /// The enum with references and closures.
    Holder,
    /// The list of references.
    Refs,
    /// The list of closures.
    Fns,
    /// The enum in an `Rc` object.
    Shared,
    /// An operation of a handler.
    Perform,
    /// The enum with a linear value.
    Linear,
}

const KINDS: [Kind; 9] = [
    Kind::Vecs,
    Kind::Nodes,
    Kind::Nodes,
    Kind::Holder,
    Kind::Refs,
    Kind::Fns,
    Kind::Shared,
    Kind::Perform,
    Kind::Linear,
];

/// A program while the generator writes it.
struct Gen {
    rng: Rng,
    names: usize,
    kinds: Vec<Kind>,
}

impl Gen {
    fn has(&self, k: Kind) -> bool {
        self.kinds.contains(&k)
    }

    /// A new name.
    fn name(&mut self) -> String {
        self.names += 1;
        format!("z{}", self.names)
    }

    fn one(&mut self, all: &[&str]) -> String {
        self.rng.pick(all).to_string()
    }

    /// A value of `N`.
    fn node(&mut self) -> String {
        self.one(&[
            "One(3)",
            "Many([4, 5])",
            "Two(A([6]), [7])",
            "Two(B(1), [8])",
            "Nop",
        ])
    }

    /// A place of an `N`.
    fn node_place(&mut self) -> String {
        let last = if self.has(Kind::Shared) { "h.n" } else { "n" };
        self.one(&["n", "n", "m", "ns[0]", last])
    }

    /// A value of `&u64`.
    fn reference(&mut self) -> String {
        let p = self.node_place();
        let from = format!("or(pick(&{p}), r)");
        self.one(&["&v[0]", "&w[0]", "r", "r", &from, "or(first(&rs), r)"])
    }

    /// A value of `fn()`.
    fn closure(&mut self) -> String {
        let set = self.one(if self.has(Kind::Shared) {
            &["|| set(&h)"]
        } else {
            &["noop"]
        });
        self.one(&[
            "noop",
            "|| v.clear()",
            "|| w.push(1)",
            "|| show(r)",
            "|| bump(&n)",
            "|| bump(&m)",
            "|| { n = Nop }",
            "|| { m = One(1) }",
            "|| { r = &w[0] }",
            "|| { e = Ref(&v[0]) }",
            "|| { rs = End }",
            &set,
        ])
    }

    /// A value of `E`.
    fn holder(&mut self) -> String {
        let (r, f) = (self.reference(), self.closure());
        self.one(&[
            &format!("Ref({r})"),
            &format!("Run({f})"),
            &format!("Both({r}, {f})"),
            "All(&v)",
            "All(&w)",
            "Node(&n)",
            "Node(&m)",
            "Non",
        ])
    }

    /// Up to two statements.
    fn stmts(&mut self, depth: usize) -> String {
        let n = self.rng.pick(&[0, 1, 1, 2]);
        if n == 0 {
            return "()".to_string();
        }
        let all: Vec<String> = (0..n).map(|_| self.stmt(depth.saturating_sub(1))).collect();
        all.join("; ")
    }

    /// A `match` on a place of an `N`.
    fn match_node(&mut self, depth: usize) -> String {
        let p = self.node_place();
        let by_ref = self.rng.chance(75) || !["n", "m"].contains(&p.as_str());
        let (mut open, mut end, mut on) = (String::new(), "", p.clone());
        if by_ref {
            on = self.name();
            if self.rng.chance(20) {
                open = format!("for {on} in ns[] {{ ");
                end = " }";
            } else {
                open = format!("let {on} = &{p}; ");
            }
        }
        let inner = self.stmts(depth.saturating_sub(1));
        let last = self.one(&["r = &q[0]", "show(&q[0])", "q.clear()"]);
        let part = format!("match a {{ A(q) => {{ {inner}; {last} }}, B(q) => () }}");
        let all = if by_ref { "e = All(x)" } else { "e = All(&x)" };
        let arms = [
            format!("One(y) => {{ {} }}", self.stmts(depth)),
            format!(
                "Many(x) => {{ {}; {}; {} }}",
                self.one(&["r = &x[0]", "()", "x.push(3)", all]),
                self.stmts(depth),
                self.one(&["print(x[0])", "x.clear()", "()", "show(&x[0])"])
            ),
            format!(
                "Two(a, x) => {{ {}; {} }}",
                self.stmts(depth),
                self.one(&["show(&x[0])", "r = &x[0]", "()", &part])
            ),
            format!("Nop => {{ {} }}", self.stmts(depth)),
        ];
        format!("{open}match {on} {{ {} }}{end}", arms.join(", "))
    }

    /// A `match` on the value `e`.
    fn match_holder(&mut self, depth: usize) -> String {
        let ends: [(&str, &[&str]); 5] = [
            ("Ref(x)", &["show(x)", "r = x", "()"]),
            ("Run(f)", &["f()", "g = f"]),
            (
                "Both(x, f)",
                &["f(); show(x)", "show(x); f()", "r = x; f()"],
            ),
            ("All(x)", &["print(x.len())", "show(&x[0])", "r = &x[0]"]),
            ("Node(x)", &["r = or(pick(x), r)", "bump(x)", "()"]),
        ];
        let mut arms: Vec<String> = Vec::new();
        for (pattern, last) in ends {
            let (body, last) = (self.stmts(depth), self.one(last));
            arms.push(format!("{pattern} => {{ {body}; {last} }}"));
        }
        arms.push("Non => ()".to_string());
        format!("match e {{ {} }}", arms.join(", "))
    }

    /// A statement with at most `depth` levels of `match` in it.
    fn stmt(&mut self, depth: usize) -> String {
        let kinds = self.kinds.clone();
        match self.rng.pick(&kinds) {
            Kind::Vecs => {
                let (f, r) = (self.closure(), self.reference());
                self.one(&[
                    "v.clear()",
                    "v.push(5)",
                    "v = [4]",
                    "show(r)",
                    "show(r)",
                    "g()",
                    &format!("g = {f}"),
                    &format!("r = {r}"),
                    "w.clear()",
                ])
            }
            Kind::Nodes => {
                let (p, n) = (self.node_place(), self.node());
                match self.rng.below(20) {
                    0..=2 => format!("{p} = {n}"),
                    3 => format!("bump(&{p})"),
                    4 => self.one(&["give(n)", "give(m)"]),
                    5..=7 => format!("r = or(pick(&{p}), r)"),
                    8 => self.one(&[
                        &format!("ns.push({n})"),
                        "ns.clear()",
                        &format!("n = m; m = {n}"),
                        "m = Two(A([1]), [2])",
                    ]),
                    9 | 10 => "show(r)".to_string(),
                    _ if depth == 0 => "show(r)".to_string(),
                    _ => self.match_node(depth),
                }
            }
            Kind::Holder => {
                let e = self.holder();
                match self.rng.below(20) {
                    0..=6 => format!("e = {e}"),
                    7..=9 => self.one(&[
                        "look(e)",
                        "let k = e; look(k)",
                        "es.push(e)",
                        "look(es[0])",
                        &format!("es[0] = {e}"),
                    ]),
                    10 | 11 => "show(r)".to_string(),
                    _ if depth == 0 => "show(r)".to_string(),
                    _ => self.match_holder(depth),
                }
            }
            Kind::Refs => {
                let r = self.reference();
                match self.rng.below(5) {
                    0 | 1 => {
                        let l = self.one(&["rs", "End"]);
                        format!("rs = More({r}, {l})")
                    }
                    2 => self.one(&[
                        "show_all(rs); rs = End",
                        "rs = End",
                        "r = or(first(&rs), r)",
                    ]),
                    _ => {
                        let body = self.stmts(depth.saturating_sub(1));
                        let last = self.one(&["show(x)", "r = x", "rs = q"]);
                        format!("match rs {{ More(x, q) => {{ {body}; {last} }}, End => () }}")
                    }
                }
            }
            Kind::Fns => {
                let f = self.closure();
                self.one(&[
                    &format!("fs = Next({f}, fs)"),
                    &format!("fs = Next({f}, Stop)"),
                    "run_all(fs); fs = Stop",
                    "match fs { Next(f, q) => { f(); fs = q }, Stop => () }",
                    "match fs { Next(f, q) => { g = f; run_all(q) }, Stop => () }; fs = Stop",
                ])
            }
            Kind::Shared => {
                let n = self.node();
                self.one(&[
                    "set(&h)",
                    &format!("h.n = {n}"),
                    "bump(&h.n)",
                    "r = or(pick(&h.n), r)",
                    "show(r)",
                    "let h2 = h.clone(); set(&h2)",
                ])
            }
            Kind::Perform => self.one(&["t(1)", "t(2)", "show(r)"]),
            Kind::Linear => self.one(&[
                "l = Has(begin(3))",
                "l = Not",
                "close(l); l = Not",
                "close(l); l = Has(begin(4))",
                "match l { Has(t) => { rollback(t); l = Not }, Not => () }",
                "match l { Has(t) => rollback(t), Not => () }; l = Not",
            ]),
        }
    }

    /// A statement of the function: at times in an `if` or in a loop.
    fn top(&mut self) -> String {
        let c = self.one(&["c", "d"]);
        match self.rng.below(100) {
            0..=11 => format!("if {c} {{ {} }}", self.stmt(2)),
            12..=15 => format!("if {c} {{ {} }} else {{ {} }}", self.stmt(2), self.stmt(2)),
            16..=23 => {
                let (i, a, b) = (self.name(), self.stmt(2), self.stmt(1));
                format!("let {i} = 0; while {i} < 2 {{ {i} = {i} + 1; {a}; {b} }}")
            }
            _ => self.stmt(2),
        }
    }

    /// Puts a part of the statements `body` into a `handle`.
    fn handle(&mut self, body: &mut Vec<String>) {
        let mut clause = Vec::new();
        if self.rng.chance(35) {
            clause.push(self.stmt(1));
        }
        if self.rng.chance(85) {
            clause.push("resume(())".to_string());
        }
        if self.rng.chance(35) {
            clause.push(self.stmt(1));
        }
        clause.push("()".to_string());
        let end = self.rng.below(body.len() + 1);
        let start = self.rng.below(end + 1);
        let mut inner: Vec<String> = body.splice(start..end, []).collect();
        inner.extend(["t(1)".to_string(), "()".to_string()]);
        body.insert(
            start,
            format!(
                "handle T {{ fn t(k) {{ {} }} }} in {{ {} }}",
                clause.join("; "),
                inner.join("; ")
            ),
        );
    }

    /// The locals of the function.
    fn locals(&mut self) -> Vec<String> {
        let mut out = vec![
            "let v: Vec<u64> = [1, 2]".to_string(),
            "let w: Vec<u64> = [3]".to_string(),
            format!("let n = {}", self.node()),
            format!("let m = {}", self.node()),
            format!("let ns: Vec<N> = [{}, {}]", self.node(), self.node()),
        ];
        if self.has(Kind::Shared) {
            out.push(format!("let h = Rc.new(C {{ n: {}, k: 0 }})", self.node()));
        }
        if self.has(Kind::Linear) {
            out.push(self.one(&["let l = Not", "let l = Has(begin(1))"]));
        }
        let lets: [(&str, &[&str]); 6] = [
            ("r", &["&w[0]", "&v[0]", "or(pick(&n), &w[0])"]),
            ("g", &["noop", "noop", "|| v.clear()", "|| show(r)"]),
            (
                "e",
                &[
                    "Non",
                    "Ref(r)",
                    "Run(noop)",
                    "Ref(&v[0])",
                    "All(&v)",
                    "Node(&n)",
                    "Both(&w[0], || v.clear())",
                ],
            ),
            ("es: Vec<E>", &["[Non]", "[Ref(r)]", "[All(&v)]"]),
            ("rs", &["End", "More(r, End)", "More(&v[0], End)"]),
            (
                "fs",
                &["Stop", "Next(noop, Stop)", "Next(|| v.clear(), Stop)"],
            ),
        ];
        for (name, values) in lets {
            out.push(format!("let {name} = {}", self.one(values)));
        }
        out
    }
}

/// The program of the seed `seed`, with its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let mut kinds: Vec<Kind> = Vec::new();
    for _ in 0..2 + rng.below(4) {
        kinds.push(rng.pick(&KINDS));
    }
    let mut g = Gen {
        rng,
        names: 0,
        kinds,
    };
    let mut lines = g.locals();
    let mut body: Vec<String> = (0..2 + g.rng.below(4)).map(|_| g.top()).collect();
    if g.rng.chance(50) {
        body.push(g.one(&["show(r)", "look(e)", "g()", "show_all(rs)", "run_all(fs)"]));
    }
    let performs = g.has(Kind::Perform);
    if performs {
        g.handle(&mut body);
    }
    lines.extend(body);
    if g.has(Kind::Linear) && g.rng.chance(80) {
        lines.push("close(l)".to_string());
    }
    let mut row: Vec<&str> = Vec::new();
    if performs {
        row.push("T");
    }
    if g.has(Kind::Shared) {
        row.push("mut(C.n)");
    }
    let row = if row.is_empty() {
        String::new()
    } else {
        format!(" / {}", row.join(", "))
    };
    let calls: String = ["true, true", "true, false", "false, true", "false, false"]
        .iter()
        .map(|args| {
            if performs {
                format!("    handle T {{ fn t(k) {{ resume(()) }} }} in {{ case({args}) }}\n")
            } else {
                format!("    case({args})\n")
            }
        })
        .collect();
    let src = format!(
        "{HEAD}\nfn case(c: bool, d: bool){row} {{\n    {}\n}}\nfn main() {{\n{calls}}}\n",
        lines.join("\n    ").replace("; ", "\n    ")
    );
    let kind = match (performs, g.has(Kind::Shared), g.has(Kind::Linear)) {
        (true, ..) => "handler",
        (_, true, _) => "rc",
        (_, _, true) => "linear",
        _ => "plain",
    };
    (src, kind.to_string())
}

/// The cases and their outcomes, computed one time for the tests.
fn outcomes() -> &'static [(Case, Outcome)] {
    static ALL: OnceLock<Vec<(Case, Outcome)>> = OnceLock::new();
    ALL.get_or_init(|| seeded::outcomes("ENUM_VALUES", COUNT, program))
}

#[test]
fn each_fault_of_an_enum_payload_is_an_error() {
    seeded::assert_sound("ENUM_VALUES", outcomes());
}

/// The most bodies of the cases that have no proof while the checker accepts
/// their function (the soundness gap of track P), at the last count. When a
/// change closes a part of the gap, decrease the count.
/// The function values of calls and scopes in the mirror (PR #402) close
/// 4 bodies: 1997.
/// The retries of the enum payloads (unread versions, operands with no
/// place, closure values with references, wider copies, values with no
/// reference, and the check of B1rc in each retry) close 1089 more: 908.
/// Wide closure values (a closure list that holds itself, closure values
/// of one family with other joins or other captures) close 117 more: 791.
/// Results with a wildcard group of the object of an `Rc` handle (a borrow
/// through the handle at each depth) close 77 more: 714.
/// Versions of enum values with other places (program 371: copies of a
/// payload and borrows through a reference with more groups with the
/// places of the source, wide closure families with makers, values with no
/// reference, the retries of `NO_REF` after other reasons) close 344 more:
/// 370.
/// The values that a clause or a closure stores (program 372: a function
/// item is a value with no reference, and a kill at a node that runs no
/// code is not an end) close 2 more: 368.
/// The copies of the frames and the versions of a part in more shapes
/// (program 444) close 4 more: 364.
const GAP_BODIES: usize = 364;

/// The proof coverage of the cases: the count of the bodies in the gap must
/// not grow.
#[test]
fn the_proof_gap_of_the_enum_payloads_does_not_grow() {
    let gap = seeded::gap("ENUM_VALUES", outcomes());
    assert_eq!(
        gap, GAP_BODIES,
        "the soundness gap of the enum payloads changes: {gap}, at most {GAP_BODIES}"
    );
}
