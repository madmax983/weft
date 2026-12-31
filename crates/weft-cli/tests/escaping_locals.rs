//! Code stores a reference to its own local in a list that lives longer (hole
//! hunt round 41).
//!
//! `fn g(h: &Vec<&u64>) { handle E { fn e() { let x = [5]; h.push(&x[0]);
//! resume(()) } } in { e() } }`: the reference is no longer valid when the
//! clause ends, but the list of the caller has it. The code can be in each
//! place of a function, and the value can be a reference or a closure.
//!
//! The test makes each combination of its parts. `ESCAPING_LOCALS_FROM` and
//! `ESCAPING_LOCALS_COUNT` select some of them.

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes};

/// A part of a program: a name, and its text.
type Part = (&'static str, &'static str);

/// The effects and the callees of each program. `TY` is the type of the items.
const HEAD: &str = "struct B { l: Vec<TY>, n: u64 }
effect Ea { fn put(a: TY) }
effect Ed { fn into(l: &Vec<TY>, a: TY) }
effect Eg { fn gg() }
fn app(f: fn()) { f() }
fn wrap(f: fn()) -> fn() { || f() }
fn putl(l: &Vec<TY>, a: TY) { l.push(a) }
fn give(f: fn(TY), a: TY) { f(a) }
";

/// A kind of item.
struct Kind {
    /// The type.
    ty: &'static str,
    /// A value that is always valid.
    init: &'static str,
    /// The use of the item `@`.
    read: &'static str,
    /// The value that refers to `x`.
    value: &'static str,
}

/// The kinds of items.
const KINDS: [Kind; 3] = [
    Kind {
        ty: "&u64",
        init: "&z",
        read: "print(@)",
        value: "&x[0]",
    },
    Kind {
        ty: "fn()",
        init: "|| ()",
        read: "{ let j = @; j() }",
        value: "|| print(x[0])",
    },
    Kind {
        ty: "fn()",
        init: "|| ()",
        read: "{ let j = @; j() }",
        value: "wrap(|| print(x[0]))",
    },
];

/// The type of `h`, its first value, and the list in it.
const TARGETS: [(&str, &str, &str); 3] = [
    ("Vec<TY>", "[@]", "h"),
    ("B", "B { l: [@], n: 1 }", "h.l"),
    ("Rc<B>", "Rc.new(B { l: [@], n: 1 })", "h.l"),
];

/// How the code puts the value `$` in the list `@`.
const STORES: [Part; 6] = [
    ("push", "@.push($)"),
    ("assign", "@[0] = $"),
    ("callee", "putl(&@, $)"),
    ("callback", "give(|a| @.push(a), $)"),
    ("operation", "put($)"),
    ("argument", "into(&@, $)"),
];

/// Where the code `@` with its local is.
const PLACES: [Part; 9] = [
    ("body", "let x: Vec<u64> = [5]; @"),
    ("block", "{ let x: Vec<u64> = [5]; @ }"),
    ("closure", "let c = || { let x: Vec<u64> = [5]; @ }; c()"),
    ("callback", "app(|| { let x: Vec<u64> = [5]; @ })"),
    (
        "made closure",
        "let c = wrap(|| { let x: Vec<u64> = [5]; @ }); c()",
    ),
    (
        "clause",
        "handle Eg { fn gg() { let x: Vec<u64> = [5]; @; resume(()) } } in { gg() }",
    ),
    (
        "after a resume",
        "handle Eg { fn gg() { resume(()); let x: Vec<u64> = [5]; @ } } in { gg() }",
    ),
    (
        "clause in a closure",
        "let c = || { handle Eg { fn gg() { let x: Vec<u64> = [5]; @; resume(()) } } in { gg() } }; c()",
    ),
    (
        "closure in a clause",
        "handle Eg { fn gg() { let c = || { let x: Vec<u64> = [5]; @ }; c(); resume(()) } } in { gg() }",
    ),
];

/// What the code is: a function, a closure, or a closure that a function
/// makes. The last one has a local that lives as long as the list.
const FORMS: [&str; 4] = ["function", "closure", "maker", LONG];

/// The form with a correct program.
const LONG: &str = "long local";

/// The program with number `seed`.
fn program(seed: u64) -> (String, String) {
    let mut n = usize::try_from(seed).unwrap();
    let mut take = |len: usize| {
        let part = n % len;
        n /= len;
        part
    };
    let kind = &KINDS[take(KINDS.len())];
    let (ty, init, list) = TARGETS[take(TARGETS.len())];
    let (store, stores) = STORES[take(STORES.len())];
    let (place, code) = PLACES[take(PLACES.len())];
    let form = FORMS[take(FORMS.len())];

    let code = if form == LONG {
        code.replace("let x: Vec<u64> = [5]; ", "")
    } else {
        code.to_string()
    };
    let stored = stores.replace('@', list).replace('$', kind.value);
    // The handler has only the operation that the code uses.
    let (effect, clause) = match store {
        "operation" => ("Ea", format!("fn put(a) {{ {list}.push(a); resume(()) }}")),
        "argument" => ("Ed", "fn into(l, a) { l.push(a); resume(()) }".to_string()),
        _ => ("", String::new()),
    };
    let body = code.replace('@', &stored);
    let body = if clause.is_empty() {
        body
    } else {
        format!("handle {effect} {{ {clause} }} in {{ {body} }}")
    };
    let (item, call) = match form {
        "function" => (format!("fn g(h: &{ty}) {{ {body} }}\n"), "g(&h)".into()),
        "closure" => (
            String::new(),
            format!("let g = |h: &{ty}| {{ {body} }}; g(&h)"),
        ),
        "maker" => (
            format!("fn mg(h: &{ty}) -> fn() {{ || {{ {body} }} }}\n"),
            "let g = mg(&h); g()".into(),
        ),
        _ => (String::new(), body),
    };
    let item_read = kind.read.replace('@', &format!("{list}[{list}.len() - 1]"));
    let src = format!(
        "{HEAD}{item}fn main() {{ let z: u64 = 7; let x: Vec<u64> = [5]; let h: {ty} = {}; {call}; {item_read} }}\n",
        init.replace('@', kind.init)
    )
    .replace("TY", kind.ty);
    (
        src,
        format!("{}, {ty}, {store}, {place}, {form}", kind.value),
    )
}

#[test]
fn a_reference_to_a_local_does_not_leave_its_code() {
    let all = KINDS.len() * TARGETS.len() * STORES.len() * PLACES.len() * FORMS.len();
    let results = outcomes("ESCAPING_LOCALS", u64::try_from(all).unwrap(), program);
    assert_sound("ESCAPING_LOCALS", &results);
    // The correct programs that the checker refuses. The facts do not model
    // each function value of an operation (W0708). An `Rc` object can live
    // longer than each local (W0204). A clause that stores one argument in
    // another one is a known false error.
    let bad: Vec<&str> = results
        .iter()
        .filter(|(c, o)| {
            let modeled = !o.text.contains("W0708")
                && !c.kind.contains("Rc<B>")
                && !c.kind.contains(", argument, ");
            c.kind.ends_with(LONG) && o.rejected && modeled
        })
        .map(|(c, _)| c.kind.as_str())
        .collect();
    assert!(bad.is_empty(), "false errors: {} {bad:#?}", bad.len());
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    assert!(faults * 2 > results.len(), "{faults} of {}", results.len());
}
