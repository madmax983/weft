//! A differential test of the checker for callbacks that get callbacks (hole
//! hunt round 38).
//!
//! A function `pass` gives callbacks (and references) to code of the caller,
//! which is a callback too: `fn pass(z: fn(fn() -> &Vec<u64>), a: fn() ->
//! &Vec<u64>) { z(a) }`. The code uses, changes, stores into or passes on what
//! the callbacks give back. `pass` knows none of the values: `main` must see
//! what the code does with them.
//!
//! `pass` gives a callback as it is or in a closure of its own. The code comes
//! as a value, in a list, in a tuple, or as the result of a callback. The call
//! is in a closure, a task, a loop, a clause, a recursion or a second function.
//!
//! `GIVEN_CALLBACKS_FROM` and `GIVEN_CALLBACKS_COUNT` select other seeds
//! (`differential/seeded.rs`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod differential;

use differential::seeded::{assert_sound, outcomes, Rng};
use std::fmt::Write as _;

/// The callees of each program.
const HEAD: &str = "fn call(f: fn()) { f() }
fn it(f: fn() -> &Vec<u64>) { f().push(1) }
fn mk(q: &Vec<u64>) -> fn() -> &Vec<u64> { || q }
fn mr(q: &Vec<&u64>) -> fn() -> &Vec<&u64> { || q }
fn mu(q: &Vec<u64>) -> fn() -> &u64 { || &q[0] }
";

/// A kind of parameter of the code: the type, the statements that use it, and
/// the values of `main`.
///
/// In a statement `@` is the parameter and `#` a number. `$` and a letter is
/// another parameter: `$u` a `&u64`, `$v` a `&Vec<u64>`, `$r` a `&Vec<&u64>`,
/// `$g` a `fn()`, `$c` the parameter of kind `gv`, `$a` of kind `au`.
struct Kind {
    name: &'static str,
    ty: &'static str,
    uses: &'static [&'static str],
    values: &'static [&'static str],
}

/// The kinds.
const KINDS: [Kind; 14] = [
    Kind {
        name: "gv",
        ty: "fn() -> &Vec<u64>",
        uses: &[
            "@().clear()",
            "@().push(1)",
            "print(@().len())",
            "let q# = @(); q#.clear()",
        ],
        values: &["|| &w", "|| k", "|| &v", "mk(&w)", "mk(k)"],
    },
    Kind {
        name: "gr",
        ty: "fn() -> &Vec<&u64>",
        uses: &[
            "@().push($u)",
            "@().clear()",
            "print(@()[0])",
            "let q# = @(); q#.push($u)",
        ],
        values: &["|| &l", "|| c", "mr(&l)", "mr(c)"],
    },
    Kind {
        name: "gu",
        ty: "fn() -> &u64",
        uses: &["$r.push(@())", "print(@())", "let q# = @(); print(q#)"],
        values: &["|| &w[0]", "|| p", "|| l[0]", "|| &v[0]", "mu(&w)"],
    },
    Kind {
        name: "au",
        ty: "fn(&u64)",
        uses: &["@($u)", "let t# = [7]; @(&t#[0])"],
        values: &["|a| l.push(a)", "|a| c.push(a)", "|a| print(a)"],
    },
    Kind {
        name: "gg",
        ty: "fn() -> fn()",
        uses: &["let q# = @(); q#()", "call(@())"],
        values: &[
            "|| || w.clear()",
            "|| || print(l[0])",
            "|| || l.push(&v[0])",
        ],
    },
    Kind {
        name: "gf",
        ty: "fn() -> &Vec<fn()>",
        uses: &["@().push($g)", "let q# = @(); let h# = q#[0]; h#()"],
        values: &["|| &m"],
    },
    Kind {
        name: "gs",
        ty: "fn() -> (&Vec<u64>, u64)",
        uses: &[
            "let q# = @(); q#.0.clear()",
            "let q# = @(); print(q#.0.len())",
        ],
        values: &["|| (&w, 1)", "|| (k, 1)"],
    },
    Kind {
        name: "ac",
        ty: "fn(fn())",
        uses: &["@($g)", "let t# = [5]; @(|| print(t#[0]))"],
        values: &["|h| h()", "|h| m.push(h)", "|h| { h(); l.clear() }"],
    },
    Kind {
        name: "ag",
        ty: "fn(fn() -> &Vec<u64>)",
        uses: &["@($c)", "@(|| $v)", "let t# = [5]; @(|| &t#)"],
        values: &[
            "|h| h().clear()",
            "|h| print(h().len())",
            "it",
            "|h| l.push(&h()[0])",
        ],
    },
    Kind {
        name: "ax",
        ty: "fn(fn(&u64))",
        uses: &["@($a)", "@(|e| $a(e))", "@(|e| print(e))"],
        values: &["|h| h(&w[0])", "|h| h(p)"],
    },
    Kind {
        name: "u",
        ty: "&u64",
        uses: &["print(@)", "$r.push(@)"],
        values: &["&w[0]", "&v[0]", "p", "l[0]"],
    },
    Kind {
        name: "r",
        ty: "&Vec<&u64>",
        uses: &["@.push($u)", "print(@[0])", "@.clear()"],
        values: &["&l", "c"],
    },
    Kind {
        name: "v",
        ty: "&Vec<u64>",
        uses: &["@.clear()", "print(@.len())"],
        values: &["&w", "&v", "k"],
    },
    Kind {
        name: "g",
        ty: "fn()",
        uses: &["@()"],
        values: &[
            "|| w.clear()",
            "|| print(l[0])",
            "|| l.push(&v[0])",
            "|| v.clear()",
        ],
    },
];

/// The kinds that are callbacks with a parameter or a result.
const CALLBACKS: usize = 10;

/// A parameter of the code: its name and its kind.
type Param = (&'static str, &'static Kind);

/// One of the parameters `params` for the letter `want` of a statement.
fn other(rng: &mut Rng, params: &[Param], want: char) -> Option<String> {
    let kinds: &[(&str, &str)] = match want {
        'u' => &[("u", ""), ("gu", "()")],
        'v' => &[("v", ""), ("gv", "()")],
        'r' => &[("r", ""), ("gr", "()")],
        'g' => &[("g", "")],
        'c' => &[("gv", "")],
        _ => &[("au", "")],
    };
    let all: Vec<String> = params
        .iter()
        .flat_map(|(name, kind)| {
            let of = kinds.iter().filter(move |(k, _)| *k == kind.name);
            of.map(move |(_, call)| format!("{name}{call}"))
        })
        .collect();
    (!all.is_empty()).then(|| rng.pick(&all))
}

/// A statement of the code that uses parameter `param`, with number `n`.
fn statement(rng: &mut Rng, params: &[Param], param: Param, n: usize) -> String {
    let mut text = rng
        .pick(param.1.uses)
        .replace('@', param.0)
        .replace('#', &n.to_string());
    for want in ['u', 'v', 'r', 'g', 'c', 'a'] {
        let hole = format!("${want}");
        if text.contains(&hole) {
            match other(rng, params, want) {
                Some(x) => text = text.replace(&hole, &x),
                None => return "()".to_string(),
            }
        }
    }
    text
}

/// The body of the code: a statement for each parameter.
fn code(rng: &mut Rng, params: &[Param]) -> String {
    let mut out = String::new();
    for (n, &p) in params.iter().enumerate() {
        let _ = write!(out, "{}; ", statement(rng, params, p, n));
    }
    out + "()"
}

/// What `pass` gives to the code for a parameter: the value, or a closure that
/// runs it.
fn given(rng: &mut Rng, (name, kind): Param) -> String {
    let get = kind.ty.starts_with("fn()");
    let put = kind.ty.starts_with("fn(") && !get;
    match rng.chance(40) {
        true if get => format!("|| {name}()"),
        true if put => format!("|y| {name}(y)"),
        _ => name.to_string(),
    }
}

/// The program of `seed` and its kind.
fn program(seed: u64) -> (String, String) {
    let mut rng = Rng(seed);
    let n = rng.pick(&[1, 2, 2, 3]);
    let mut params: Vec<Param> = Vec::new();
    for (i, name) in ["a", "b", "d"].into_iter().take(n).enumerate() {
        let kinds = if i == 0 { CALLBACKS } else { KINDS.len() };
        params.push((name, &KINDS[rng.below(kinds)]));
    }
    if rng.chance(50) {
        params.reverse();
    }
    let typed: Vec<String> = params
        .iter()
        .map(|(x, k)| format!("{x}: {}", k.ty))
        .collect();
    let typed = typed.join(", ");
    let names: Vec<&str> = params.iter().map(|x| x.0).collect();
    let names = names.join(", ");
    let tys: Vec<&str> = params.iter().map(|x| x.1.ty).collect();
    let ty = format!("fn({})", tys.join(", "));
    let mut text = HEAD.to_string();
    let _ = writeln!(text, "fn code({typed}) {{ {} }}", code(&mut rng, &params));
    let args: Vec<String> = params.iter().map(|&p| given(&mut rng, p)).collect();
    let args = args.join(", ");
    let closure = format!("|{typed}| {{ {} }}", code(&mut rng, &params));
    let value = if rng.chance(50) { "code" } else { &closure };
    // How `pass` gets the code.
    let (zt, value, call) = match rng.below(6) {
        0 => (
            format!("Vec<{ty}>"),
            format!("[{value}]"),
            format!("let z0 = z[0]; z0({args})"),
        ),
        1 => (
            format!("({ty}, u64)"),
            format!("({value}, 1)"),
            format!("let z0 = z.0; z0({args})"),
        ),
        2 => (
            format!("fn() -> {ty}"),
            "|| code".to_string(),
            format!("let z0 = z(); z0({args})"),
        ),
        _ => (ty, value.to_string(), format!("z({args})")),
    };
    let mut body = call;
    if rng.chance(30) {
        let p = params[rng.below(params.len())];
        let _ = write!(body, "; {}", statement(&mut rng, &params, p, 20));
    }
    body.push_str("; ()");
    let mut run = "pass";
    let kind = rng.pick(&[
        "plain",
        "plain",
        "plain",
        "a closure",
        "a task",
        "a loop",
        "a clause",
        "a recursion",
        "two functions",
    ]);
    match kind {
        "a closure" => body = format!("let c0 = || {{ {body} }}; c0()"),
        "a task" => body = format!("scope {{ s => s.spawn(|| {{ {body} }}); () }}"),
        "a loop" => body = format!("for i0 in 0..2 {{ {body} }}"),
        "a clause" => {
            let _ = writeln!(text, "effect E {{ fn op({typed}) }}");
            body = format!(
                "handle E {{ fn op({names}) {{ {body}; resume(()) }} }} in {{ op({names}) }}"
            );
        }
        "a recursion" => body = format!("if n > 0 {{ pass(z, {names}, n - 1) }}; {body}"),
        "two functions" => {
            run = "far";
            let _ = writeln!(
                text,
                "fn far(z: {zt}, {typed}, n: u64) {{ pass(z, {names}, n) }}"
            );
        }
        _ => {}
    }
    let _ = writeln!(text, "fn pass(z: {zt}, {typed}, n: u64) {{ {body}; () }}");
    let values: Vec<&str> = params.iter().map(|p| rng.pick(p.1.values)).collect();
    let mut run = format!("{run}({value}, {}, 1)", values.join(", "));
    if rng.chance(15) {
        let other = rng.pick(&["print(w[0])", "print(l[0])", "()"]);
        run = format!("scope {{ s => s.spawn(|| {run}); {other} }}");
    }
    let kept = rng.pick(&["", "let r = &w[0]; "]);
    let change = rng.pick(&["", "w.clear(); ", "v.clear(); "]);
    let used = match rng.below(3) {
        0 => "()",
        1 if !kept.is_empty() => "print(r)",
        _ => "print(l[0])",
    };
    let _ = writeln!(
        text,
        "fn main() {{ let w = [1, 2]; let v = [3, 4]; let l: Vec<&u64> = [&v[1]]; {}{kept}{run}; \
         {change}{used} }}",
        locals(&values)
    );
    if std::env::var_os("GIVEN_CALLBACKS_PRINT").is_some() {
        eprintln!("{text}");
    }
    (text, kind.to_string())
}

/// The locals of `main` that the values `values` use.
fn locals(values: &[&str]) -> String {
    let uses = |name: &str| {
        let words = |v: &&str| v.split(|c: char| !c.is_alphanumeric()).any(|x| x == name);
        values.iter().any(words)
    };
    [
        ("k", "let k = &w; "),
        ("c", "let c = &l; "),
        ("p", "let p = &w[0]; "),
        ("m", "let m: Vec<fn()> = [|| w.clear()]; "),
    ]
    .into_iter()
    .filter(|(name, _)| uses(name))
    .map(|(_, text)| text)
    .collect()
}

#[test]
fn the_caller_sees_what_code_does_with_its_callbacks() {
    let results = outcomes("GIVEN_CALLBACKS", 3000, program);
    assert_sound("GIVEN_CALLBACKS", &results);
    // The programs are not all clean and not all wrong.
    let faults = results.iter().filter(|(_, o)| o.fault.is_some()).count();
    let accepted = results.iter().filter(|(_, o)| !o.rejected).count();
    assert!(faults * 20 > results.len(), "{faults} faults");
    assert!(accepted * 10 > results.len(), "{accepted} accepted");
}
