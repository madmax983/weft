//! Parallel chains (stages F1 and F2 of ADR 0029). The corpus programs
//! 376 and 377 have the clean cases and the races. Here are the messages, the cases with no proof
//! yet, and the chains that have no join.

use weft_check::check_source;
use weft_sema::Options;
use weft_syntax::diag::{Diagnostic, Severity};

/// The errors of the program `src` after a struct type.
fn errors(src: &str) -> Vec<Diagnostic> {
    let src = format!("struct P {{ x: u64 }}\n{src}\nfn main() {{}}");
    let mut diags = check_source("chains", &src, Options::default()).diags;
    diags.retain(|d| d.severity == Severity::Error);
    diags
}

fn codes(src: &str) -> Vec<String> {
    let codes = errors(src).into_iter();
    codes.map(|d| format!("{:?}", d.code)).collect()
}

/// The function `f` with the statement `body` over `v: &{ty}`.
fn over(ty: &str, body: &str) -> String {
    format!("fn f(v: &{ty}) / mut(v[]..), par {{ {body} }}")
}

#[test]
fn an_item_that_is_a_reference_can_be_the_value_of_another_item() {
    let write = "v.par_iter().for_each(|p| { p.x = 1 })";
    assert_eq!(codes(&over("Vec<&P>", write)), ["W0405"]);
    let read = "let r = v.par_iter().map(|p| p.x).collect()";
    assert!(codes(&over("Vec<&P>", read)).is_empty());
}

#[test]
fn a_list_of_the_items_keeps_their_places() {
    let src = |then: &str| {
        format!(
            "fn f(v: &Vec<P>) -> u64 / mut(v), par {{
                 let r = v.par_iter().map(|p| p).collect()
                 {then}
                 r[0].x
             }}"
        )
    };
    assert_eq!(codes(&src("v.push(P { x: 1 })")), ["W0301"]);
    assert!(codes(&src("v[0].x = 2")).is_empty());
}

/// Stage F4 of ADR 0029: the body does not know that two runs of `f` get
/// different items.
#[test]
fn a_step_that_is_a_parameter_can_get_values_only() {
    let src = |step: &str| {
        format!("fn f(v: &Vec<u64>, g: fn({step}) -> u64) / par {{ let r = v.par_iter()")
    };
    let values = format!("{}.map(|x| x + 0).map(g).collect() }}", src("u64"));
    assert!(codes(&values).is_empty(), "{:?}", codes(&values));
    let items = format!("{}.map(g).collect() }}", src("&u64"));
    assert_eq!(codes(&items), ["W0405"]);
}

#[test]
fn a_chain_needs_a_join() {
    for body in [
        "v.par_iter()",
        "v.par_chunks(2)",
        "let c = v.par_iter().map(|p| p.x)",
        "for p in v.par_iter() { }",
    ] {
        let e = errors(&over("Vec<P>", body));
        assert_eq!(e.len(), 1, "{body}: {e:?}");
        assert_eq!(e[0].message, "this parallel chain does not end");
    }
    let e = errors(&over(
        "Vec<P>",
        "v.par_iter().filter(|p| p.x > 1).collect()",
    ));
    assert_eq!(e.len(), 1, "{e:?}");
    assert_eq!(e[0].message, "a parallel chain has no step `filter`");
}

#[test]
fn a_step_needs_its_arguments() {
    for (chain, message) in [
        (
            "zip(v)",
            "`zip` needs the start of another chain, such as `other.par_iter()`",
        ),
        (
            "zip(v.par_iter().map(|p| p.x))",
            "`zip` needs the start of another chain, such as `other.par_iter()`",
        ),
        (
            "reduce(|a, b| a)",
            "`reduce` needs a start value and a function: `reduce(0, |a, b| a + b)`",
        ),
        ("map()", "this step of a parallel chain needs one function"),
        (
            "enumerate(1)",
            "this step of a parallel chain has no arguments",
        ),
    ] {
        let e = errors(&over(
            "Vec<P>",
            &format!("v.par_iter().{chain}.for_each(|p| {{ }})"),
        ));
        assert!(e.iter().any(|d| d.message == message), "{chain}: {e:?}");
    }
}

/// The function of `reduce` can run while a step runs: a native backend does
/// not wait for the last step.
#[test]
fn the_function_of_reduce_and_the_steps_are_in_a_race() {
    let src = |g: &str| {
        over(
            "Vec<P>",
            &format!("let t = v.par_iter().map(|p| {{ p.x += 1; p.x }}).reduce(0, |a, b| {g})"),
        )
    };
    assert!(codes(&src("a + b")).is_empty());
    assert!(codes(&src("a + b + v[0].x")).contains(&"W0405".to_string()));
}

/// The closures of all items share `z`.
#[test]
fn a_task_that_runs_the_closures_of_the_items_has_their_races() {
    let src = |join: &str| {
        format!(
            "fn f(v: &Vec<u64>) / par {{
                 let z = 0
                 let r = v.par_iter().map(|i| || {{ z += 1; z }}).{join}
             }}"
        )
    };
    assert!(codes(&src("collect()")).is_empty());
    assert!(codes(&src("reduce(|| 0, |a, b| || a() + b())")).is_empty());
    for join in [
        "map(|f| f()).collect()",
        "reduce(|| 0, |a, b| { let t = a() + b(); || t })",
    ] {
        assert!(codes(&src(join)).contains(&"W0405".to_string()), "{join}");
    }
}

/// A new list lives to the end of the chain only.
#[test]
fn the_items_of_a_new_list() {
    assert!(codes(&over(
        "Vec<P>",
        "let r = [1, 2].par_iter().map(|x| x + 0).collect()"
    ))
    .is_empty());
    let keep = "let r = [1, 2].par_iter().collect(); print(\"{r[0]}\")";
    assert_eq!(codes(&over("Vec<P>", keep)), ["W0301"]);
}

#[test]
fn reduce_of_references_gives_a_reference() {
    let src = |then: &str| {
        format!(
            "fn f(v: &Vec<P>) -> u64 / mut(v), par {{
                 let r = v.par_iter().reduce(v.get(0), |a, b| if a.x > b.x {{ a }} else {{ b }})
                 {then}
                 r.x
             }}"
        )
    };
    assert_eq!(codes(&src("v.push(P { x: 1 })")), ["W0301"]);
    assert!(codes(&src("v[0].x = 2")).is_empty());
}

#[test]
fn chains_nest_to_a_limit() {
    let nest = |n: usize| {
        let ty = format!("{}u64{}", "Vec<".repeat(n), ">".repeat(n));
        let mut body = "let z = x0".to_string();
        for i in 0..n {
            let from = if i + 1 == n {
                "v".into()
            } else {
                format!("x{}", i + 1)
            };
            body = format!("{from}.par_iter().for_each(|x{i}| {{ {body} }})");
        }
        codes(&format!("fn f(v: &{ty}) / par {{ {body} }}"))
    };
    assert!(nest(4).is_empty());
    assert_eq!(nest(5), ["W0115"]);
}

/// The code of a chain has hidden names, and two copies of each step. No
/// message shows them.
#[test]
fn a_message_names_the_chain() {
    let bodies = [
        "let n = 0; v.par_iter().for_each(|p| { n += 1 })",
        "v.par_iter().for_each(|p| { p.x = v[0].x })",
        "v.par_chunks(2).for_each(|c| { v.push(P { x: 1 }) })",
        "v.par_iter().map(|p, q| 1).collect()",
        "v.par_iter().map(|p| p.zz).collect()",
        "v.par_iter().map(3).collect()",
        "v.par_chunks(true).for_each(|c| { })",
        "let r: Vec<bool> = v.par_iter().map(|p| p.x).collect()",
        "v.par_iter().zip(v.par_iter()).for_each(|p, q| { p.x = q.x })",
        "v.par_iter().enumerate().for_each(|i, p| { v[i].x = 1 })",
        "(0..3).par_iter().for_each(|i| { v[i].x = 1 })",
        "let n = 0; let t = v.par_iter().map(|p| p.x).reduce(0, |a, b| { n += 1; a })",
        "let t = v.par_iter().map(|p| p.x).reduce(true, |a, b| a)",
        "let t = v.par_iter().map(|p| p.x).reduce(0, |a| a)",
        "let t = v.par_iter().map(|p| p.x).reduce(0, |a, b| a.zz)",
        "(true..false).par_iter().for_each(|i| { })",
    ];
    for body in bodies {
        let e = errors(&over("Vec<P>", body));
        assert!(!e.is_empty(), "{body}");
        let mut texts: Vec<String> = Vec::new();
        for d in &e {
            let mut text = format!("{} {:?}", d.message, d.span);
            for n in &d.notes {
                text.push_str(&n.text);
            }
            for hidden in ["' ", "'0", "[..k]", "[k..]", "`fork`", "fork task"] {
                assert!(!text.contains(hidden), "{body}: {text}");
            }
            assert!(!texts.contains(&text), "{body}: two times: {text}");
            texts.push(text);
        }
    }
}

#[test]
fn a_method_of_the_program_can_start_a_chain() {
    let src = "struct Bag { ps: Vec<P> }
         impl Bag { fn par_iter(self) -> &[P] in self.ps[] { &self.ps[] } }
         fn f(b: &Bag) / par, mut(b.ps[].x) { b.par_iter().for_each(|p| { p.x = 1 }) }";
    assert!(codes(src).is_empty(), "{:?}", codes(src));
}
