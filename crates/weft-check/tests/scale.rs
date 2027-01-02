//! The checker stays fast on large functions.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fmt::Write as _;
use std::time::{Duration, Instant};

use weft_check::{check_counted, check_source, Cause, Work as CheckWork};
use weft_sema::Options;
use weft_syntax::SourceFile;

/// The result of `run` and the least time of at most three runs. It stops at the
/// first run below one second, the limit of the tests that use it. Another process
/// on the machine can make one run slow; slow code makes all of them slow.
fn least_time<T>(mut run: impl FnMut() -> T) -> (T, Duration) {
    let mut least = Duration::MAX;
    let mut runs = 0;
    loop {
        let start = Instant::now();
        let out = run();
        least = least.min(start.elapsed());
        runs += 1;
        if runs == 3 || least < Duration::from_secs(1) {
            return (out, least);
        }
    }
}

/// `n` times: a reference, a mutation that invalidates it, and a use. Each
/// `let` makes a new reference with the same name.
fn rebind(n: usize) -> String {
    let mut s = String::from("fn big(v: &Vec<u32>) / mut(v) {\n");
    s.push_str(&"    let r = &v[0]\n    v.push(1)\n    print(r)\n".repeat(n));
    s.push_str("}\n");
    s
}

#[test]
fn rebound_references_check_quickly() {
    let n = 1000;
    let src = rebind(n);
    let c = check_source("rebind.wf", &src, Options::default());
    let facts = &c.analysis.bodies[0].facts;
    let (r, work) = check_counted(facts);
    assert_eq!(r.violations.error.len(), n);
    assert_eq!(r.invalidations.len(), n);
    // The evidence of each error is the push just before the use.
    let file = SourceFile::new("rebind.wf", src.as_str());
    for inv in &r.invalidations {
        let at = file.line(facts.node(inv.at).span);
        let used = file.line(facts.node(inv.used_at).span);
        assert_eq!(at + 1, used, "{inv:?}");
    }
    // The first checker took more than 30 s: it searched from each
    // invalidating node. Now each reference has three searches in the part of
    // the graph that can reach its uses: the part, the propagation and the
    // evidence. A temporary reference has one. The parts are small, so the
    // sum of their sizes is about linear in the size of the function.
    assert!(work.searches <= 4 * n as u64 + 1, "{work:?}");
    assert!(work.part_nodes <= 3 * facts.nodes.len() as u64, "{work:?}");
    assert_eq!(work.overlaps, 0, "{work:?}");
}

/// A name, the number of uses `n`, the program, a test for the cause, and
/// true if the node just before each use invalidates it.
type CauseCase = (&'static str, usize, String, fn(&Cause) -> bool, bool);

/// A program for each other cause of W0301, with `n` uses of an invalid
/// reference. In the `lend` and `wildcard` programs, each `let` makes a new
/// reference and each reference has `n` invalidating nodes. In the `move`,
/// `scope end` and `unwound` programs, one reference has `n` invalidating
/// nodes. The `move` program is smaller. It has a moved variable and a
/// temporary reference for each use, and the checker runs one search for each
/// of them. In the `unwound` program, the abort path of each handled body
/// leaves the scope of a local (`unwound_at`), and so does the normal path.
/// The end of the scope on the normal path comes first, so it is the evidence.
/// In the `move part` and `release` programs, each reference has one
/// invalidating node.
fn causes() -> Vec<CauseCase> {
    causes_of([500, 500, 300, 1000, 300, 300, 300])
}

/// The programs of [`causes`], with `n[i]` uses for cause `i`.
fn causes_of(n: [usize; 7]) -> Vec<CauseCase> {
    let program = |n: usize, head: &str, prelude: &str, body: &str| {
        format!("{head} {{\n{prelude}{}}}\n", body.repeat(n))
    };
    vec![
        (
            "lend",
            n[0],
            program(
                n[0],
                "fn big(f: fn(&Vec<u32>), v: &Vec<u32>)",
                "",
                "    let r = &v[0]\n    f(v)\n    print(r)\n",
            ),
            |c| matches!(c, Cause::Lend(_)),
            true,
        ),
        (
            "wildcard",
            n[1],
            program(
                n[1],
                "fn big(g: fn(&Vec<u32>) -> &u32, v: &Vec<u32>) / mut(v)",
                "",
                "    let r = g(v)\n    v.push(1)\n    print(r)\n",
            ),
            |c| matches!(c, Cause::Mutation(_)),
            true,
        ),
        (
            "move",
            n[2],
            format!(
                "fn take(v: Vec<u32>) {{}}\n{}",
                program(
                    n[2],
                    "fn big()",
                    "    let keep = Vec.new()\n    keep.push(1)\n    let r = &keep[0]\n",
                    "    let v = Vec.new()\n    v.push(1)\n    r = &v[0]\n    take(v)\n    print(r)\n",
                )
            ),
            |c| matches!(c, Cause::Move(_)),
            true,
        ),
        (
            "scope end",
            n[3],
            format!(
                "struct Entity {{ hp: i32 }}\n{}",
                program(
                    n[3],
                    "fn big()",
                    "    let keep = Entity { hp: 1 }\n    let r = &keep.hp\n",
                    "    { let inner = Entity { hp: 2 }; r = &inner.hp }\n    print(r)\n",
                )
            ),
            |c| matches!(c, Cause::ScopeEnd(_)),
            true,
        ),
        (
            "move part",
            n[4],
            format!(
                "struct In {{ x: Vec<u64> }}\nstruct Out {{ a: In, b: In }}\nfn take(i: In) {{}}\n{}",
                program(
                    n[4],
                    "fn big()",
                    "",
                    "    let s = Out { a: In { x: Vec.new() }, b: In { x: Vec.new() } }\n    let r = &s.a.x\n    take(s.a)\n    print(r.len())\n",
                )
            ),
            |c| matches!(c, Cause::MovePart(_)),
            true,
        ),
        (
            "unwound",
            n[5],
            format!(
                "struct Entity {{ hp: i32 }}\n{}",
                program(
                    n[5],
                    "fn big()",
                    "    let keep = Entity { hp: 1 }\n    let r = &keep.hp\n",
                    "    handle Fail { fn fail(m) { () } } in {\n        let inner = Entity { hp: 2 }\n        r = &inner.hp\n        fail(\"x\")\n    }\n    print(r)\n",
                )
            ),
            // The `ir` facts give the cause `Unwound` (the old facts gave
            // `ScopeEnd`).
            |c| matches!(c, Cause::Unwound(_)),
            false,
        ),
        (
            "release",
            n[6],
            format!(
                "struct Entity {{ hp: i32 }}\nstruct World {{ entities: Vec<Entity> }}\neffect Peek {{ fn peek(e: &Entity) }}\n{}",
                program(
                    n[6],
                    "fn big(world: &World) / mut(world.entities)",
                    "",
                    "    handle Peek {\n        fn peek(e) {\n            resume(())\n            print(e.hp)\n        }\n    } in {\n        peek(&world.entities[0])\n        world.entities.clear()\n    }\n",
                )
            ),
            |c| matches!(c, Cause::Release(_)),
            true,
        ),
    ]
}

/// The bound of the searches for each use of an invalid reference. With the
/// facts of the `ir` pipeline, a move of a part gives 14 searches for each
/// use (300 uses: 4200; 1000 uses: 14000), so the work stays linear. The
/// other causes give at most 6.
fn searches_per_use(cause: &str) -> u64 {
    if cause == "move part" {
        15
    } else {
        6
    }
}

/// The evidence search is the same for each cause: one search for each
/// reference. One search for each invalidating node would take much longer.
#[test]
fn each_cause_checks_quickly() {
    for (name, n, src, cause, next) in causes() {
        let c = check_source("causes.wf", &src, defaults());
        let Some(body) = c.analysis.bodies.iter().find(|b| b.facts.name == "big") else {
            panic!("{name}: no body");
        };
        let facts = &body.facts;
        if name == "unwound" {
            assert!(facts.unwound_at.len() >= n, "{name}");
        }
        let (r, work) = check_counted(facts);
        assert_eq!(r.violations.error.len(), n, "{name}");
        assert_eq!(r.invalidations.len(), n, "{name}");
        let file = SourceFile::new("causes.wf", src.as_str());
        for inv in &r.invalidations {
            assert!(cause(&inv.cause), "{name}: {inv:?}");
            let at = file.line(facts.node(inv.at).span);
            let used = file.line(facts.node(inv.used_at).span);
            assert!(at < used, "{name}: {inv:?}");
            if next {
                assert_eq!(at + 1, used, "{name}: {inv:?}");
            }
        }
        // A few searches for each use, not one for each invalidating node,
        // each in a small part of the graph.
        assert!(
            work.searches <= searches_per_use(name) * n as u64 + 50,
            "{name}: {work:?}"
        );
        assert!(
            work.part_nodes <= 3 * facts.nodes.len() as u64,
            "{name}: {work:?}"
        );
        assert!(work.overlaps <= 2 * n as u64, "{name}: {work:?}");
    }
}

/// The work of the checker grows linearly for each cause of W0301 with 1000
/// uses of an invalid reference, and for the mutations of [`rebind`]. A clock
/// is not stable on a loaded machine, so the test counts the work.
///
/// References that point into the same places share their witnesses. The
/// search of each reference runs in the part of the graph that can reach its
/// uses from a witness. A gen node reaches only nodes of its own strongly
/// connected component or of a later one, so the part has no node of an
/// earlier component than the first gen node.
#[test]
fn each_cause_checks_in_linear_work() {
    let mut cases = causes_of([1000; 7]);
    cases.push((
        "mutation",
        1000,
        rebind(1000),
        |c| matches!(c, Cause::Mutation(_)),
        true,
    ));
    for (name, n, src, cause, _) in cases {
        let c = check_source("causes.wf", &src, defaults());
        let Some(body) = c.analysis.bodies.iter().find(|b| b.facts.name == "big") else {
            panic!("{name}: no body");
        };
        let (r, work) = check_counted(&body.facts);
        assert_eq!(r.violations.error.len(), n, "{name}");
        assert!(r.invalidations.iter().all(|i| cause(&i.cause)), "{name}");
        let nodes = body.facts.nodes.len() as u64;
        assert!(
            work.searches <= searches_per_use(name) * n as u64 + 50,
            "{name}: {work:?}"
        );
        assert!(work.part_nodes <= 3 * nodes, "{name}: {work:?}");
    }
}

/// A name, a program with `n` references, the expected number of errors, and
/// the code of the errors.
type LongCase = (&'static str, String, usize, &'static str);

/// Programs where many references or moved variables live long: each one is
/// made at the start and used at the end, so the part of the graph between
/// them is large. `fields` and `refs` have no error, `refs, one push` has an
/// error for each reference after one mutation, and `refs, push in a loop`
/// has them in a loop. `moves` declares each vector at the start and moves
/// each one late (W0302).
fn long_lived(n: usize) -> Vec<LongCase> {
    let lets = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let uses = lets(&|i| format!("    print(r{i})\n"));
    let refs = lets(&|i| format!("    let r{i} = &v[{i}]\n"));
    vec![
        (
            "fields",
            format!(
                "struct S {{ a: u64, b: u64 }}\nfn big(s: &S) / mut(s.b) {{\n{}{uses}    s.b = 2\n}}\n",
                lets(&|i| format!("    let r{i} = &s.a\n"))
            ),
            0,
            "W0301",
        ),
        (
            "refs",
            format!("fn big(v: &Vec<u32>) / mut(v) {{\n{refs}{uses}    v.push(1)\n}}\n"),
            0,
            "W0301",
        ),
        (
            "refs, one push",
            format!("fn big(v: &Vec<u32>) / mut(v) {{\n{refs}    v.push(1)\n{uses}}}\n"),
            n,
            "W0301",
        ),
        (
            "refs, push in a loop",
            format!(
                "fn big(v: &Vec<u32>) / mut(v) {{\n{refs}    loop {{\n{uses}        v.push(1)\n    }}\n}}\n"
            ),
            n,
            "W0301",
        ),
        (
            "moves",
            format!(
                "fn big() {{\n{}{}}}\n",
                lets(&|i| format!("    let v{i} = Vec.new()\n")),
                lets(&|i| if i == 0 {
                    String::new()
                } else {
                    format!("    if v{i}.len() == 0 {{ v{i} = v{} }}\n", i - 1)
                })
            ),
            0,
            "W0302",
        ),
    ]
}

/// The work of the checker grows linearly when many references or moved
/// variables live long ([`long_lived`]). The witnesses of the references
/// into one place are found once. Each part starts at the first gen node of
/// its search. When the parts of the references with the same witness nodes
/// have cost as much as the graph, the references share one search of the
/// whole graph.
#[test]
fn long_lived_references_check_in_linear_work() {
    let n = 1000;
    for (name, src, errors, code) in long_lived(n) {
        let c = check_source("long.wf", &src, Options::default());
        assert!(
            c.analysis.diags.is_empty(),
            "{name}: {:?}",
            c.analysis.diags
        );
        let Some(body) = c.analysis.bodies.iter().find(|b| b.facts.name == "big") else {
            panic!("{name}: no body");
        };
        let (r, work) = check_counted(&body.facts);
        let found = match code {
            "W0301" => r.violations.error.len(),
            _ => r.violations.use_after_move.len(),
        };
        assert_eq!(found, errors, "{name}");
        let nodes = body.facts.nodes.len() as u64;
        assert!(work.searches <= 4 * n as u64, "{name}: {work:?}");
        assert!(work.part_nodes <= 3 * nodes, "{name}: {work:?}");
        assert!(work.shared <= 1, "{name}: {work:?}");
    }
}

/// `n` references into one place and `n` mutations of the place: the
/// mutations before the uses, after the uses, and in a loop with the uses.
fn one_place(n: usize) -> Vec<(&'static str, String, usize)> {
    let mut refs = String::new();
    let mut uses = String::new();
    for i in 0..n {
        let _ = writeln!(refs, "    let r{i} = &v[0]");
        let _ = writeln!(uses, "    print(r{i})");
    }
    let pushes = "    v.push(1)\n".repeat(n);
    let head = "fn big(v: &Vec<u32>) / mut(v) {\n";
    vec![
        ("pushes, uses", format!("{head}{refs}{pushes}{uses}}}\n"), n),
        ("uses, pushes", format!("{head}{refs}{uses}{pushes}}}\n"), 0),
        (
            "loop",
            format!("{head}{refs}    loop {{\n{uses}{pushes}    }}\n}}\n"),
            n,
        ),
    ]
}

/// The references into one place share their gen list ([`one_place`]). Each
/// mutation is a witness for each reference, so a gen list for each
/// reference costs `n` times `n`. With one list for the place, the work stays
/// linear.
#[test]
fn references_into_one_place_share_their_gen_list() {
    let n = 1000;
    for (name, src, errors) in one_place(n) {
        let c = check_source("one.wf", &src, Options::default());
        let facts = &c.analysis.bodies[0].facts;
        let (r, work) = check_counted(facts);
        assert_eq!(r.violations.error.len(), errors, "{name}");
        let nodes = facts.nodes.len() as u64;
        assert!(
            work.gen_nodes <= 3 * nodes,
            "{name}: {nodes} nodes, {work:?}"
        );
        assert!(work.part_nodes <= 3 * nodes, "{name}: {work:?}");
    }
}

/// The shapes of [`one_place`] check in time with `n = 4000`. Before, the
/// fact generator made the region of each reference that lives long
/// (`Holders::finish_parts`) also for a reference with one version, so the
/// shape "pushes, uses" took about 70 s in a release build.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn references_into_one_place_check_in_time() {
    for (name, src, errors) in one_place(4000) {
        let start = std::time::Instant::now();
        let c = check_source("one.wf", &src, Options::default());
        let time = start.elapsed();
        eprintln!("{name}: {time:?}");
        assert_eq!(c.diags.len(), errors, "{name}");
        assert!(time.as_millis() < 5000, "{name}: {time:?}");
    }
}

/// The loop cases of [`long_lived`] with the facts of the `ir` pipeline and
/// the groups A and B on (the preview of stage F10a): the analysis of the
/// loop widens at its head, the facts have one node for each statement, and
/// the work of the checker stays linear. A chain of `n` locals that rotate
/// their values in a loop needs `n` visits of the head, and gives one error.
#[test]
fn long_lived_references_in_a_loop_check_in_linear_work_with_the_ir_facts() {
    let n = 1000;
    let opts = || Options {
        ir_groups: weft_sema::Groups::parse("AB").unwrap(),
        ..Options::default()
    };
    let lets = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let mut chain =
        String::from("struct E { hp: u64 }\nfn big(w: &Vec<E>, d: &Vec<u64>) / mut(w) {\n");
    let m = 100;
    for i in 0..m {
        let _ = writeln!(chain, "    let r{i} = &d[0]");
    }
    chain.push_str("    let k = 0\n    while k < 3 {\n");
    for i in 0..m - 1 {
        let _ = writeln!(chain, "        r{i} = r{}", i + 1);
    }
    let _ = writeln!(
        chain,
        "        r{} = &w[0].hp\n        k += 1\n    }}",
        m - 1
    );
    chain.push_str("    w.clear()\n    print(r0)\n}\n");
    let cases = vec![
        (
            "refs, push in a loop",
            format!(
                "fn big(v: &Vec<u32>) / mut(v) {{\n{}    loop {{\n{}        v.push(1)\n    }}\n}}\n",
                lets(&|i| format!("    let r{i} = &v[{i}]\n")),
                lets(&|i| format!("    print(r{i})\n"))
            ),
            n,
        ),
        ("a chain of locals", chain, 1),
    ];
    for (name, src, errors) in cases {
        let c = check_source("long.wf", &src, opts());
        assert!(
            c.analysis
                .ir_scope
                .as_ref()
                .is_some_and(weft_sema::Scope::in_scope),
            "{name}: {:?}",
            c.analysis
                .ir_scope
                .as_ref()
                .and_then(|s| s.fallback.clone())
        );
        let Some(body) = c.analysis.bodies.iter().find(|b| b.facts.name == "big") else {
            panic!("{name}: no body");
        };
        let (r, work) = check_counted(&body.facts);
        assert_eq!(r.violations.error.len(), errors, "{name}");
        let nodes = body.facts.nodes.len() as u64;
        assert!(work.searches <= 4 * n as u64, "{name}: {work:?}");
        assert!(work.part_nodes <= 3 * nodes, "{name}: {work:?}");
        assert!(work.shared <= 1, "{name}: {work:?}");
    }
}

/// `n` blocks, each with a local, a reference into it and a use. Each local
/// and each reference has a search of its own.
fn blocks(n: usize) -> String {
    let mut s = String::from("struct E { hp: u64 }\nfn f() {\n");
    for i in 0..n {
        let _ = writeln!(
            s,
            "    {{ let x{i} = Vec.new()\n      x{i}.push(1)\n      let r = &x{i}[0]\n      print(r) }}"
        );
    }
    s.push_str("}\n");
    s
}

/// `n` struct types and a function with a local of each. Each local shows its
/// type, and the names come from the definitions with no copy (QR15).
fn many_types(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        let _ = writeln!(s, "struct S{i} {{ x: u64 }}");
    }
    s.push_str("fn f() {\n");
    for i in 0..n {
        let _ = writeln!(s, "    let a{i} = S{i} {{ x: 1 }}");
    }
    s.push_str("}\n");
    s
}

/// A struct with `n` fields, a function that gives each field a new value,
/// and a function that makes the struct with a literal.
fn many_fields(n: usize) -> String {
    let fields: Vec<String> = (0..n).map(|i| format!("f{i}: u64")).collect();
    let values: Vec<String> = (0..n).map(|i| format!("f{i}: 1")).collect();
    let mut s = format!(
        "struct Big {{ {} }}\nfn set(b: &Big) / mut(b) {{\n",
        fields.join(", ")
    );
    for i in 0..n {
        let _ = writeln!(s, "    b.f{i} = 1");
    }
    let _ = write!(
        s,
        "}}\nfn make() -> Big {{ Big {{ {} }} }}\n",
        values.join(", ")
    );
    s
}

/// An enum with `n` variants and a `match` with an arm for each.
fn many_variants(n: usize) -> String {
    let variants: Vec<String> = (0..n).map(|i| format!("V{i}(u64)")).collect();
    let arms: Vec<String> = (0..n).map(|i| format!("V{i}(x) => x")).collect();
    format!(
        "enum E {{ {} }}\nfn f(e: E) -> u64 {{ match e {{ {} }} }}\n",
        variants.join(", "),
        arms.join(", ")
    )
}

/// `n` handlers one after the other, each around one operation.
fn many_handlers(n: usize) -> String {
    let mut s = String::from("effect Note { fn note(x: u64) }\nfn f() {\n");
    for i in 0..n {
        let _ = writeln!(
            s,
            "    handle Note {{ fn note(x) {{ resume(()) }} }} in note({i})"
        );
    }
    s.push_str("}\n");
    s
}

/// Sema and the checker take less than 5 s for 4000 blocks with a local and
/// a reference each, for 3200 types with a local each, for a struct with
/// 16000 fields, for a `match` of 8000 variants and for 4000 handlers. The
/// first checker searched the whole function for each variable. Sema copied
/// the names of all types for each local, searched the fields and the
/// variants by name, compared each `mut` place of a signature with each other
/// one, compared each field of a struct literal with each given field, gave
/// each variant all the arms of a `match`, and looked at all the earlier
/// values, calls, locals and edges for each handler. Then these shapes took
/// 2 s to 11 s in a release build.
///
/// The default options run the `ir` pipeline (Phase R deleted the old
/// pipeline), and [`ir`] gives the same options. The gate record of stage
/// C1.4 in `docs/plan/core-ir.md` §5 gives about 1 s to 2 s for these shapes
/// with the `ir` pipeline. The old bound of 2 s was for the old pipeline
/// (0.06 s to 0.6 s). Quadratic passes made `blocks` take 61 s (the versions
/// of track P stage P1 for each node), `handlers` 14 s (each perform joined
/// into each clause, each handler looked at each body, each run node searched
/// the node table) and the checker 5 s more on `handlers` (a list of flags
/// for each node and each moved variable in the verified flow analyses). Now
/// the shapes take about 0.1 s to 1.7 s in a release build.
///
/// A clock is not stable on a loaded machine. So the bound is about three to
/// fifty times the time of a release build, and the test runs only in a
/// release build: `cargo test --release -p weft-check --test scale`. CI runs
/// it. Each of the quadratic passes above takes more than the bound. In a
/// debug build, [`many_locals_check`] checks the same shapes, smaller, with no
/// clock.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn many_locals_check_in_time() {
    assert_eq!(ir(), Options::default());
    for (name, src) in many_locals([4000, 3200, 16000, 8000, 4000]) {
        let start = std::time::Instant::now();
        let c = check_source("many.wf", &src, Options::default());
        let time = start.elapsed();
        eprintln!("{name}: {time:?}");
        assert!(c.ok(), "{name}: {:?}", c.diags);
        assert!(time.as_millis() < 5000, "{name}: {time:?}");
    }
}

/// `n` lists, each in a block, each with a first store after a change of
/// the stored place (corpus program 534). Each list gets a version of its
/// own, so each store is clean.
fn list_stores(n: usize) -> String {
    let mut src = String::from("fn f() {\n    let v = [1]\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "    {{ let x{i} = Vec.new()\n      v.push(1)\n      x{i}.push(&v[0])\n      print(x{i}[0]) }}"
        );
    }
    src.push_str("}\n");
    src
}

/// The same blocks as [`list_stores`] with a reference in place of each
/// list: the same nodes and changes, and no list versions.
fn ref_stores(n: usize) -> String {
    let mut src = String::from("fn f() {\n    let v = [1]\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "    {{ let x{i} = [1]\n      v.push(1)\n      let r = &x{i}[0]\n      print(r) }}"
        );
    }
    src.push_str("}\n");
    src
}

/// The check of many lists with first stores ([`list_stores`]) takes less
/// than four times the check of the same blocks with references
/// ([`ref_stores`]); it takes about two times now. So a pass for the list
/// versions that is quadratic in the number of lists fails the test: with
/// walks of `Holders::first_stores` to the end of the body, 2000 lists took
/// 34 s in a release build (the references take about 0.5 s). The rest of
/// the check of these blocks is not linear (four times the blocks take
/// about six times the time), so the test compares the two shapes at one
/// size, not one shape at two sizes. The filter of the rebinds of the
/// versions is one pass over `rebound_at` for all the lists, not one pass
/// for each list.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn many_list_stores_check_in_time() {
    let n = 8000;
    let time = |name: &str, src: String| {
        let (c, took) = least_time(|| check_source("lists.wf", &src, Options::default()));
        assert!(c.ok(), "{name}: {:?}", c.diags);
        eprintln!("{n} {name}: {took:?}");
        took
    };
    let refs = time("references", ref_stores(n));
    let lists = time("lists", list_stores(n));
    assert!(lists.as_secs() < 30, "{n} lists: {lists:?}");
    assert!(
        lists < refs * 4,
        "{n} lists: {lists:?}, {n} references: {refs:?}"
    );
}

/// The shapes of [`many_locals_check_in_time`], with the sizes `n`.
fn many_locals(n: [usize; 5]) -> [(&'static str, String); 5] {
    [
        ("blocks", blocks(n[0])),
        ("types", many_types(n[1])),
        ("fields", many_fields(n[2])),
        ("variants", many_variants(n[3])),
        ("handlers", many_handlers(n[4])),
    ]
}

/// The shapes of [`many_locals_check_in_time`] check with no error in a debug
/// build too, and the work of the checker for the blocks grows linearly.
#[test]
fn many_locals_check() {
    for (name, src) in many_locals([1000, 300, 1000, 1000, 100]) {
        let c = check_source("many.wf", &src, Options::default());
        assert!(c.ok(), "{name}: {:?}", c.diags);
        for b in &c.analysis.bodies {
            let (_, work) = check_counted(&b.facts);
            let nodes = b.facts.nodes.len() as u64;
            assert!(work.part_nodes <= 3 * nodes, "{name}: {work:?}");
        }
    }
}

/// A walk through a function value: `cur = step(cur)`, `calls` times in a
/// straight line, then in `loops` loops. The result of each call points into
/// the wildcard place of its argument. With `push`, a mutation of `head.next`
/// invalidates `cur` before its last use.
fn walk(calls: usize, loops: usize, push: bool) -> String {
    let mut s = String::from(
        "struct Node { val: u64, next: Vec<Node> }\n\
         fn walk(step: fn(&Node) -> &Node, head: &Node, n: u64) / mut(head.next) {\n\
         \x20   let cur = step(head)\n",
    );
    s.push_str(&"    cur = step(cur)\n".repeat(calls));
    for i in 0..loops {
        let _ = write!(
            s,
            "    let i{i} = 0\n    while i{i} < n {{ cur = step(cur)\n        i{i} += 1 }}\n"
        );
    }
    if push {
        s.push_str("    head.next.push(Node { val: 1, next: Vec.new() })\n");
    }
    s.push_str("    print(cur.val)\n}\n");
    s
}

/// A place below a wildcard place gets no deeper wildcard place, and the
/// checker compares the outermost wildcard bases only. The first checker took
/// time 2^depth: 32 calls took 47 s, and 4 loops did not finish.
///
/// Each call result
/// is a one-place wildcard place of its own, in one root, so each node of a
/// call gives to the function value a place that overlaps the places of each
/// temporary. The checker looks for the witnesses of a temporary only in its
/// region, the nodes that can reach its uses ([`weft_check::Work`]
/// `region_nodes`). Before, it looked at each node of a call for each
/// temporary: 1000 calls took 1,001,000 overlaps.
#[test]
fn nested_wildcard_places_check_quickly() {
    walks_check_quickly(Options::default());
}

/// The checks of [`nested_wildcard_places_check_quickly`] with the options
/// `opts`.
fn walks_check_quickly(opts: Options) {
    for (calls, loops) in [(32, 0), (0, 4), (64, 8), (1000, 0)] {
        for push in [false, true] {
            let src = walk(calls, loops, push);
            let c = check_source("walk.wf", &src, opts);
            assert!(c.analysis.diags.is_empty(), "{:?}", c.analysis.diags);
            let body = c.analysis.bodies.iter().find(|b| b.facts.name == "walk");
            let Some(body) = body else { panic!("no body") };
            // Each call result is a one-place wildcard place of its own, but no
            // place is below two wildcard steps.
            let nested = body.facts.places.iter().any(|p| {
                p.steps
                    .iter()
                    .filter(|s| weft_facts::is_wild_step(s))
                    .count()
                    > 1
            });
            assert!(
                !nested,
                "{calls} calls, {loops} loops: nested wildcard places"
            );
            let (r, work) = check_counted(&body.facts);
            let facts = &body.facts;
            // The versions of `cur` (track P stage P1) give one error each
            // at the same use: count the uses.
            let cur = r
                .violations
                .error
                .iter()
                .filter(|(v, _)| facts.var(*v).name == "cur")
                .map(|(_, n)| *n)
                .collect::<std::collections::BTreeSet<_>>()
                .len();
            assert_eq!(cur, usize::from(push), "{src}");
            assert!(
                work.overlaps < 20_000,
                "{calls} calls, {loops} loops: {work:?}"
            );
            // The region searches see each node a few times at most.
            let nodes = u64::try_from(facts.nodes.len()).unwrap_or(u64::MAX);
            assert!(
                work.region_nodes <= 2 * nodes,
                "{calls} calls, {loops} loops: {work:?}"
            );
        }
    }
}

/// The work of the checker for a program: the sum of the counts of the
/// checker over the bodies.
fn work_with(src: &str, opts: Options) -> CheckWork {
    let c = check_source("work.wf", src, opts);
    assert!(c.analysis.diags.is_empty(), "{:?}", c.analysis.diags);
    let mut sum = CheckWork::default();
    for b in &c.analysis.bodies {
        let (_, w) = check_counted(&b.facts);
        sum.overlaps += w.overlaps;
        sum.searches += w.searches;
        sum.part_nodes += w.part_nodes;
    }
    sum
}

/// `n` loops one after the other (QA7), and `n` updates of an untyped integer
/// (QA8).
fn seq_loops(n: usize) -> String {
    let mut s = String::from("fn f(n: u64) {\n    let s = 0\n");
    for i in 0..n {
        let _ = write!(
            s,
            "    let i{i}: u64 = 0\n    while i{i} < n {{ s += 1\n        i{i} += 1 }}\n"
        );
    }
    s.push_str("    print(s)\n}\n");
    s
}

/// A name, a program of size `n`, and a size.
type Shape = (&'static str, fn(usize) -> String, usize);

/// The work of the checker grows linearly with the shapes of the
/// round-2 reports: a walk through a function value in a line and in loops
/// (QA4), many loops (QA7) and many updates of an untyped integer (QA8). Each
/// count for `2n` is at most a little more than twice the count for `n`.
///
/// Before the region search, the walk in a line took 40,401 overlaps for 200 calls and 160,801
/// for 400.
#[test]
fn sema_and_check_work_grow_linearly() {
    work_grows_linearly(Options::default());
}

/// The checks of [`sema_and_check_work_grow_linearly`] with the options `opts`.
fn work_grows_linearly(opts: Options) {
    let shapes: [Shape; 4] = [
        ("walk in a line", |n| walk(n, 0, true), 200),
        ("walk in loops", |n| walk(0, n, true), 8),
        ("loops", seq_loops, 300),
        (
            "integer updates",
            |n| {
                format!(
                    "fn f() {{\n    let s = 0\n{}    print(s)\n}}\n",
                    "    s += 1\n".repeat(n)
                )
            },
            1000,
        ),
    ];
    let linear = |a: u64, b: u64| b <= 2 * a + a / 4 + 64;
    for (name, make, n) in shapes {
        let ca = work_with(&make(n), opts);
        let cb = work_with(&make(2 * n), opts);
        let pairs = [
            ("overlaps", ca.overlaps, cb.overlaps),
            ("searches", ca.searches, cb.searches),
            ("part nodes", ca.part_nodes, cb.part_nodes),
        ];
        for (what, a, b) in pairs {
            assert!(
                linear(a, b),
                "{name}: {what} {a} for {n}, {b} for {}",
                2 * n
            );
        }
    }
}

/// A program with a place field in one struct and a type `T{d-1}` of depth
/// `d`, where each level has `f` fields of the level below it. `T0` holds the
/// struct with the place field, so each of the `f` to the power `d - 1` paths
/// ends at a place field. With `back`, `T0` also holds the deepest type, so
/// the types make a cycle. A body makes `locals` new values of the deepest
/// type (review round 3, Q3-4).
fn type_dag(d: usize, f: usize, locals: usize, back: bool) -> String {
    let mut s = String::from("struct Frame: !Move { buf: [u8; 4], cur: &u8 in self.buf[] }\n");
    if back {
        let _ = writeln!(
            s,
            "struct T0 {{ x: u64, fr: Frame, back: Option<Box<T{}>> }}",
            d - 1
        );
    } else {
        s.push_str("struct T0 { x: u64, fr: Frame }\n");
    }
    for i in 1..d {
        let fields: Vec<String> = (0..f).map(|j| format!("f{j}: T{}", i - 1)).collect();
        let _ = writeln!(s, "struct T{i} {{ {} }}", fields.join(", "));
    }
    let _ = writeln!(s, "fn make() -> T{} {{ make() }}", d - 1);
    s.push_str("fn f() {\n");
    for i in 0..locals {
        let _ = writeln!(s, "    let t{i} = make()");
    }
    s.push_str("    print(1)\n}\n");
    s
}

/// A program with `n` structs that each hold a place field and an
/// `Option<Box<..>>` of each other struct, as the nodes of a syntax tree do.
/// A body makes two new values of the first struct.
fn mutual_types(n: usize) -> String {
    let mut s = String::from("struct Frame: !Move { buf: [u8; 4], cur: &u8 in self.buf[] }\n");
    for i in 0..n {
        let fields: Vec<String> = (0..n)
            .filter(|&j| j != i)
            .map(|j| format!("f{j}: Option<Box<A{j}>>"))
            .collect();
        let _ = writeln!(s, "struct A{i} {{ fr: Frame, {} }}", fields.join(", "));
    }
    s.push_str("fn make() -> A0 { make() }\nfn f() {\n    let a = make()\n    let b = make()\n    print(1)\n}\n");
    s
}

/// A chain of `n` closures in the form of the census rows
/// `r3/quality/gen3/closure_chain_*` (plan stage R0z Z10): each closure runs
/// the closure before it, and the first one pushes to `w.v`. With `bad`, a
/// reference into `w.v` is live across the run of the last one (W0301).
fn closure_chain(n: usize, bad: bool) -> String {
    let mut s = String::from("struct W { v: Vec<u64> }\nfn big(w: &W) / mut(w.v) {\n");
    s.push_str("    let r = &w.v[0]\n");
    if !bad {
        s.push_str("    print(r)\n");
    }
    s.push_str("    let c0 = || w.v.push(1)\n");
    for i in 1..n {
        let _ = writeln!(s, "    let c{i} = || c{}()", i - 1);
    }
    let _ = writeln!(s, "    c{}()", n - 1);
    if bad {
        s.push_str("    print(r)\n");
    }
    s.push_str("}\n");
    s
}

/// A chain of closures deeper than the old bound of 64 has full facts of
/// the `ir` pipeline, and the change at the bottom invalidates the
/// reference at the top (plan stage R0z Z10). The memo of the walk of a run
/// node gives the result of each level one time, so the check stays fast
/// (with no bound and no memo, a chain of 200 took 160 s: R0k-d1).
#[test]
fn a_chain_of_closures_deeper_than_64_has_full_ir_facts() {
    for n in [80, 120] {
        for bad in [false, true] {
            let src = closure_chain(n, bad);
            let opts = Options::default();
            let c = check_source("chain.wf", &src, opts);
            assert!(
                c.analysis
                    .ir_scope
                    .as_ref()
                    .is_some_and(weft_sema::Scope::in_scope),
                "{n} {bad}: {:?}",
                c.analysis
                    .ir_scope
                    .as_ref()
                    .and_then(|s| s.fallback.clone())
            );
            let Some(body) = c.analysis.bodies.iter().find(|b| b.facts.name == "big") else {
                panic!("{n}: no body");
            };
            let (r, _) = check_counted(&body.facts);
            assert_eq!(r.violations.error.len(), usize::from(bad), "{n} {bad}");
        }
    }
}

/// `n` helper closures in one body. Each helper calls the `back` helpers
/// before it (review round 3, Q3-2: `r3/quality/repro/Q3_closure_*.wf`).
fn helper_closures(n: usize, back: usize) -> String {
    let mut s = String::from("struct Out { v: Vec<u64> }\nfn render(out: &Out) / mut(out.v) {\n");
    for i in 0..n {
        let calls: Vec<String> = (i.saturating_sub(back)..i)
            .rev()
            .map(|j| format!("h{j}()"))
            .collect();
        if calls.is_empty() {
            let _ = writeln!(s, "    let h{i} = || out.v.push({i})");
        } else {
            let _ = writeln!(s, "    let h{i} = || {{ {} }}", calls.join("; "));
        }
    }
    let _ = writeln!(s, "    h{}()\n}}", n - 1);
    s
}

/// The default options. The tests of the work of the checker on the
/// causes of W0301, QA4, QA7 and QA8 used the old facts. Plan stage R3
/// removed the old pipeline: they use the facts of the `ir` pipeline.
fn defaults() -> Options {
    Options::default()
}

/// The options of the `ir` pipeline with all groups (plan stage C1, §2.7.4).
fn ir() -> Options {
    Options {
        ir_groups: weft_sema::Groups::ALL,
        ..Options::default()
    }
}

/// The programs of this file at a size that a debug build checks quickly,
/// with their names.
fn ir_cases() -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = vec![("rebind".to_string(), rebind(300))];
    for (name, _, src, _, _) in causes_of([100, 100, 60, 200, 60, 60, 60]) {
        out.push((format!("cause {name}"), src));
    }
    for (name, src, _, _) in long_lived(100) {
        out.push((format!("long {name}"), src));
    }
    for (name, src) in many_locals([300, 100, 300, 300, 40]) {
        out.push((format!("many {name}"), src));
    }
    out.push(("walk".to_string(), walk(40, 10, true)));
    out.push(("loops".to_string(), seq_loops(40)));
    out.push(("closures".to_string(), helper_closures(20, 3)));
    for back in [false, true] {
        out.push((format!("type dag {back}"), type_dag(16, 3, 5, back)));
    }
    out.push(("mutual types".to_string(), mutual_types(8)));
    out
}

/// Stage C1 (plan §2.7.4): each program of this file checks with the facts
/// of the IR with all groups on. The program is in scope, and the work of
/// the checker on each body is linear in its nodes.
#[test]
fn the_programs_of_this_file_check_with_the_ir_facts() {
    for (name, src) in ir_cases() {
        let new = check_source("scale.wf", &src, ir());
        assert!(
            new.analysis
                .ir_scope
                .as_ref()
                .is_some_and(weft_sema::Scope::in_scope),
            "{name}: {:?}",
            new.analysis
                .ir_scope
                .as_ref()
                .and_then(|s| s.fallback.clone())
        );
        for b in &new.analysis.bodies {
            let (_, work) = check_counted(&b.facts);
            let nodes = b.facts.nodes.len() as u64;
            assert!(
                work.part_nodes <= 3 * nodes,
                "{name} {}: {work:?}",
                b.facts.name
            );
        }
    }
}

/// A local that gets one of `n` function items in a chain of `if`s, the item
/// `work` (it performs `Log`) first, and a call that gives the local to a
/// parameter whose row does not allow `Log` (plan stage R0z WIDEN32).
fn widen_items(n: usize) -> String {
    let mut s = String::from("effect Log { fn log(m: i64) }\neffect Aux { fn aux() }\n");
    s.push_str("fn work() { log(1) }\n");
    for i in 0..n {
        let _ = writeln!(s, "fn calm{i}() {{ }}");
    }
    s.push_str("fn runa(f: fn() / Aux) { f() }\n");
    s.push_str("fn pick(n: u64) {\n    let g = calm0\n    if n == 0 { g = work }\n");
    for i in 1..n {
        let _ = writeln!(s, "    if n == {i} {{ g = calm{i} }}");
    }
    s.push_str("    runa(g)\n}\n");
    s
}

/// A local with more function items than `FNS_MAX` widens to `Unknown`, and
/// the widening keeps `work`: its row (or each effect) reaches W0705. Before
/// WIDEN32 the join of the widened set reported no change, the local kept the
/// last items only, and the IR pipeline accepted the program. With fewer items
/// than the limit, the local keeps each item, so W0705 names `Log` only.
#[test]
fn widened_items_keep_each_effect() {
    let max = weft_sema::analysis::domain::FNS_MAX;
    for (n, exact) in [(40, true), (max + 8, false)] {
        let src = widen_items(n);
        let c = check_source("widen.wf", &src, ir());
        let w: Vec<_> = c.diags.iter().filter(|d| d.code == "W0705").collect();
        assert_eq!(w.len(), 1, "{n}: {:?}", c.diags);
        let msg = &w[0].message;
        assert!(msg.contains("Log"), "{n}: {msg}");
        assert_eq!(!msg.contains("Async"), exact, "{n}: {msg}");
    }
}

/// A loop that adds one function item at each visit of its head: `s = (s.f)()`
/// through a ring of `n` items (plan stage R0z WIDEN32, rule 6 of
/// `analysis::widen`).
fn ring(n: usize) -> String {
    let mut src = String::from("struct S { f: fn() -> S }\n");
    for i in 0..n {
        let _ = writeln!(src, "fn s{i}() -> S {{ S {{ f: s{} }} }}", (i + 1) % n);
    }
    src.push_str(
        "fn walk(k: u64) {\n    let s = s0()\n    let i = 0\n    while i < k {\n        let g = s.f\n        s = g()\n        i = i + 1\n    }\n}\n",
    );
    src
}

/// The ring of `n` items checks with no error, in the scope of the IR facts.
fn ring_in_scope(n: usize) {
    let c = check_source("ring.wf", &ring(n), ir());
    assert!(
        c.analysis
            .ir_scope
            .as_ref()
            .is_some_and(weft_sema::Scope::in_scope),
        "{n}: {:?}",
        c.analysis
            .ir_scope
            .as_ref()
            .and_then(|s| s.fallback.clone())
    );
    assert!(c.ok(), "{n}: {:?}", c.diags);
}

/// A join that gives a new item does not count as a visit (up to `ITEM_VISITS`
/// joins), so a ring of 120 items keeps its items in the scope of the IR facts.
/// Before rule 6 the head needed about `n` visits, past `visit_bound`, and the
/// program left the scope ("a loop that the widening does not end").
#[test]
fn a_loop_that_adds_an_item_at_each_visit_stays_in_scope() {
    ring_in_scope(120);
}

/// A ring of more than `ITEM_VISITS` items: after them, the head widens the items
/// to `Unknown` and ends. About 30 s in a release build:
/// `cargo test --release -p weft-check --test scale`.
#[test]
#[cfg_attr(debug_assertions, ignore = "a large ring needs a release build")]
fn a_ring_past_the_item_visits_widens_and_ends() {
    ring_in_scope(weft_sema::analysis::widen::ITEM_VISITS + 40);
}

/// The keys of the cover of the driver for `n` W0301 errors, as the driver
/// makes them: one key for each violation, and the same key in one error
/// diagnostic each. The key `missing` has no diagnostic.
fn cover_keys(n: usize, missing: usize) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let key = |i: usize| format!("body 0: error(v{i}, n{i})").into_bytes();
    let want: Vec<Vec<u8>> = (0..n).map(key).collect();
    let have: Vec<Vec<u8>> = (0..n).filter(|&i| i != missing).map(key).collect();
    (want, have)
}

/// The cover (`weft_verified::verdict::uncovered`) finds the violation with
/// no diagnostic among many. A program with many errors has a key for each
/// one, so the cover must not compare each key with each diagnostic: with
/// that, 40000 keys took 3.6 s. The index of the keys is sorted, and a
/// binary search finds each key.
#[test]
fn the_cover_finds_one_missing_key_among_many() {
    let (want, have) = cover_keys(2000, 1234);
    assert_eq!(weft_verified::verdict::uncovered(&want, &have), [1234]);
}

/// [`the_cover_finds_one_missing_key_among_many`] with 40000 keys, in time.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn the_cover_of_many_errors_is_fast() {
    let (want, have) = cover_keys(40_000, 39_999);
    let (out, time) = least_time(|| weft_verified::verdict::uncovered(&want, &have));
    eprintln!("cover of 40000 keys: {time:?}");
    assert_eq!(out, [39_999]);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// One task with `n` captures that it writes through, none of them `uniq`:
/// W0403 for each capture, and the task is pinned. The look-up of
/// `mut_through` for each capture is a binary search in a sorted index
/// (`pair_index`), so the work does not grow with the square of `n`.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn a_task_with_many_written_captures_is_fast() {
    use weft_verified::ids::{TaskId, VarId};
    use weft_verified::task_modes::{fork_captures, stealable, TaskFacts};
    let n: u32 = 100_000;
    let caps: Vec<(TaskId, VarId)> = (0..n).map(|v| (TaskId(0), VarId(v))).collect();
    let flags = vec![false; n as usize];
    let f = TaskFacts {
        tasks: 2,
        fork: &[true, true],
        nonportable: &flags,
        uniq: &flags,
        captures: &caps,
        mut_through: &caps,
        opaque: &[],
        spawns_in: &[],
    };
    let ((hits, free), time) = least_time(|| (fork_captures(&f).unwrap(), stealable(&f).unwrap()));
    eprintln!("captures written through: {time:?}");
    assert_eq!(hits.shared_mut.len(), n as usize);
    assert!(hits.nonportable.is_empty());
    assert_eq!(free, [1]);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// One call with `n` parameters that state `in p0`, each with an argument
/// into `p0` (W0203), and `n` `@ uniq` parameters with aliased arguments
/// (W0406). Each look-up of the facts of one parameter is a binary search
/// in a sorted index (`pair_index`), not a read of all the facts of the
/// call.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn a_call_with_many_parameters_is_fast() {
    use weft_verified::ids::{NodeId, PlaceId};
    use weft_verified::sig_rules::{arg_outside, not_uniq};
    use weft_verified::w0301::{WFacts, WPlace, W0301};
    let n: u32 = 100_000;
    let w = WFacts {
        places: vec![WPlace {
            root: 0,
            parent: None,
            steps: Vec::new(),
            wildcard: false,
            one_place: false,
        }],
        nodes: 1,
        vars: 0,
        roots: 1,
        caps: 0,
        points_into: Vec::new(),
        mutates_at: Vec::new(),
        performs_at: Vec::new(),
        footprint: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        owner: Vec::new(),
        moved_at: Vec::new(),
        scope_end: Vec::new(),
        unwound_at: Vec::new(),
        releases_at: Vec::new(),
        moved_part: Vec::new(),
    };
    let s = W0301::new(w).unwrap();
    let at: Vec<(NodeId, u32, PlaceId)> = (0..n).map(|i| (NodeId(0), i, PlaceId(0))).collect();
    let keys: Vec<(NodeId, u32)> = (0..n).map(|i| (NodeId(0), i)).collect();
    let ((outside, uniq), time) = least_time(|| {
        (
            arg_outside(&s, &at, &at).unwrap(),
            not_uniq(&s, &keys, &keys).unwrap(),
        )
    });
    eprintln!("parameters of one call: {time:?}");
    assert!(outside.is_empty());
    assert_eq!(uniq.len(), n as usize);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// One function value with `n` effects at one argument (W0705), half of
/// them allowed, `n` effects that leave the body, and `n` handlers of a
/// library with clauses. The verified rules of the effect names
/// (`eff_names::effect_rules`) give each name a number with one sort of
/// the names, and find each fact `(P, I, E)` with a sorted index. So the
/// work does not grow with the square of `n`.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn many_effect_names_check_fast() {
    use weft_verified::eff_names::{effect_rules, EffTables, THandler};
    use weft_verified::ids::{HandlerId, NodeId};
    let n: u32 = 100_000;
    let names: Vec<String> = (0..n).map(|i| format!("Effect{i}")).collect();
    let performs: Vec<(NodeId, u32, String)> =
        names.iter().map(|e| (NodeId(0), 0, e.clone())).collect();
    let allowed: Vec<(NodeId, u32, String)> = performs.iter().step_by(2).cloned().collect();
    let escapes: Vec<(NodeId, String)> = names.iter().map(|e| (NodeId(1), e.clone())).collect();
    let clauses: Vec<(HandlerId, String)> = names
        .iter()
        .enumerate()
        .map(|(i, e)| (HandlerId(u32::try_from(i).unwrap_or(0)), e.clone()))
        .collect();
    let handlers: Vec<THandler> = names
        .iter()
        .map(|e| THandler {
            effect: e.clone(),
            sim_root: false,
        })
        .collect();
    let t = EffTables {
        has_signature: false,
        library: true,
        started: false,
        no_runtime: false,
        declared_effect: &[],
        escapes_at: &escapes,
        std_effects: &names,
        handlers: handlers.iter().collect(),
        clause_performs: &clauses,
        sim_run_at: &[],
        fn_arg_effect: &performs,
        param_effect: &allowed,
        fn_flow_effect: &[],
        flow_effect: &[],
    };
    let (h, time) = least_time(|| effect_rules(&t).unwrap());
    eprintln!("effect names: {time:?}");
    assert_eq!(h.arg_effect_outside.len(), n as usize / 2);
    assert!(h.root_handler_in_lib.is_empty());
    assert_eq!(h.effects, n as usize);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// `2^k` distinct strings of `2k` bytes, from `k` pairs `Aa` or `BB`. The
/// strings have equal lengths, and the byte hash `h * 31 + b` of each pair
/// is the same (`'A' * 31 + 'a' == 'B' * 31 + 'B'`). So all the strings have
/// one hash.
fn colliding_names(k: u32) -> Vec<String> {
    (0..1u32 << k)
        .map(|bits| {
            (0..k)
                .map(|j| if bits >> j & 1 == 1 { "BB" } else { "Aa" })
                .collect()
        })
        .collect()
}

/// The strings of [`colliding_names`] have one byte hash, and they are
/// distinct.
#[test]
fn the_colliding_names_have_one_hash() {
    let names = colliding_names(6);
    let hash = |s: &String| s.bytes().fold(0u64, |h, b| h * 31 + u64::from(b));
    assert!(names.iter().all(|s| hash(s) == hash(&names[0])));
    let mut sorted = names.clone();
    sorted.sort();
    sorted.dedup();
    assert_eq!(sorted.len(), names.len());
}

/// The effect names of [`colliding_names`]: `2^15` names with one byte
/// hash. The numbers of the names come from a sort of the names
/// (`eff_names::names_of`), and the index of W0705 is sorted
/// (`sorted::sort_index`). So the work does not depend on
/// the hashes. With one bucket for all the names, it took about
/// `5 * 10^8` comparisons of names.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn colliding_effect_names_check_fast() {
    use weft_verified::eff_names::{effect_rules, EffTables, THandler};
    use weft_verified::ids::{HandlerId, NodeId};
    let names = colliding_names(15);
    let n = names.len();
    let performs: Vec<(NodeId, u32, String)> =
        names.iter().map(|e| (NodeId(0), 0, e.clone())).collect();
    let allowed: Vec<(NodeId, u32, String)> = performs.iter().step_by(2).cloned().collect();
    let escapes: Vec<(NodeId, String)> = names.iter().map(|e| (NodeId(1), e.clone())).collect();
    let declared: Vec<String> = names.iter().step_by(2).cloned().collect();
    let clauses: Vec<(HandlerId, String)> = names
        .iter()
        .enumerate()
        .map(|(i, e)| (HandlerId(u32::try_from(i).unwrap_or(0)), e.clone()))
        .collect();
    let handlers: Vec<THandler> = names
        .iter()
        .map(|e| THandler {
            effect: e.clone(),
            sim_root: false,
        })
        .collect();
    let t = EffTables {
        has_signature: true,
        library: true,
        started: false,
        no_runtime: false,
        declared_effect: &declared,
        escapes_at: &escapes,
        std_effects: &names,
        handlers: handlers.iter().collect(),
        clause_performs: &clauses,
        sim_run_at: &[],
        fn_arg_effect: &performs,
        param_effect: &allowed,
        fn_flow_effect: &[],
        flow_effect: &[],
    };
    let (h, time) = least_time(|| effect_rules(&t).unwrap());
    eprintln!("colliding effect names: {time:?}");
    assert_eq!(h.effects, n);
    assert_eq!(h.unauthorized_effect.len(), n / 2);
    assert_eq!(h.arg_effect_outside.len(), n / 2);
    assert!(h.root_handler_in_lib.is_empty());
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// The keys of the cover with one byte hash: the names of
/// [`colliding_names`] in the keys of `2^15` violations. The index of the
/// cover is sorted (`verdict::has_key_sorted`), so the work does not depend
/// on the hashes.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn the_cover_of_colliding_keys_is_fast() {
    let want: Vec<Vec<u8>> = colliding_names(15)
        .into_iter()
        .map(String::into_bytes)
        .collect();
    let missing = want.len() - 1;
    let have: Vec<Vec<u8>> = want
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != missing)
        .map(|(_, k)| k.clone())
        .collect();
    let (out, time) = least_time(|| weft_verified::verdict::uncovered(&want, &have));
    eprintln!("cover of colliding keys: {time:?}");
    assert_eq!(out, [missing]);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// Keys `(k, 31 * (n - k))`: the bucket `(31 * k + 31 * (n - k)) % m` of
/// the old hash index of the pairs was the same for all `k`. A program can
/// have this shape: task `k` writes through variable `31 * (n - k)`. The
/// index of the pairs is sorted (`pair_index`), so the work does not
/// depend on the hashes.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn tasks_with_colliding_keys_are_fast() {
    use weft_verified::ids::{TaskId, VarId};
    use weft_verified::task_modes::{fork_captures, TaskFacts};
    let n: u32 = 1 << 15;
    let caps: Vec<(TaskId, VarId)> = (0..n).map(|k| (TaskId(k), VarId(31 * (n - k)))).collect();
    let flags = vec![false; 31 * n as usize + 1];
    let fork = vec![true; n as usize];
    let f = TaskFacts {
        tasks: n as usize,
        fork: &fork,
        nonportable: &flags,
        uniq: &flags,
        captures: &caps,
        mut_through: &caps,
        opaque: &[],
        spawns_in: &[],
    };
    let (hits, time) = least_time(|| fork_captures(&f).unwrap());
    eprintln!("tasks with colliding keys: {time:?}");
    assert_eq!(hits.shared_mut.len(), n as usize);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// Calls `k` with an argument at index `31 * (n - k)`: the keys `(P, I)` of
/// `param_in` had one bucket in the old hash index of the pairs. The index
/// is sorted (`pair_index`, `sorted::lower_bound`), so the work does not
/// depend on the hashes.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn calls_with_colliding_keys_are_fast() {
    use weft_verified::ids::{NodeId, PlaceId};
    use weft_verified::sig_rules::{arg_outside, not_uniq};
    use weft_verified::w0301::{WFacts, WPlace, W0301};
    let n: u32 = 1 << 15;
    let w = WFacts {
        places: vec![WPlace {
            root: 0,
            parent: None,
            steps: Vec::new(),
            wildcard: false,
            one_place: false,
        }],
        nodes: n as usize,
        vars: 0,
        roots: 1,
        caps: 0,
        points_into: Vec::new(),
        mutates_at: Vec::new(),
        performs_at: Vec::new(),
        footprint: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        owner: Vec::new(),
        moved_at: Vec::new(),
        scope_end: Vec::new(),
        unwound_at: Vec::new(),
        releases_at: Vec::new(),
        moved_part: Vec::new(),
    };
    let s = W0301::new(w).unwrap();
    let at: Vec<(NodeId, u32, PlaceId)> = (0..n)
        .map(|k| (NodeId(k), 31 * (n - k), PlaceId(0)))
        .collect();
    let keys: Vec<(NodeId, u32)> = (0..n).map(|k| (NodeId(k), 31 * (n - k))).collect();
    let ((outside, uniq), time) = least_time(|| {
        (
            arg_outside(&s, &at, &at).unwrap(),
            not_uniq(&s, &keys, &keys).unwrap(),
        )
    });
    eprintln!("calls with colliding keys: {time:?}");
    assert!(outside.is_empty());
    assert_eq!(uniq.len(), n as usize);
    assert!(time.as_millis() < 1000, "{time:?}");
}

/// The step facts of a struct with many fields: the bridge emits one
/// `step_alias` fact for each field, with the verified
/// `input_facts::step_pairs` (a sorted index of the places by root, depth
/// and class of the last step). A comparison of all pairs of places of one
/// root and one depth takes about `10^10` comparisons here. Bound 1 s, in a
/// release build.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn step_facts_of_a_wide_struct_are_fast() {
    use weft_facts::{FnFacts, RootKind, Step, StepKind};
    let n: u32 = 100_000;
    let mut f = FnFacts::default();
    let s = f.add_root("s", RootKind::Param);
    for id in 0..n {
        f.child(
            s,
            Step {
                kind: StepKind::Field { id },
                unstable: false,
            },
            ".f",
        );
    }
    let (alias, took) = least_time(|| {
        let mut alias = 0usize;
        weft_check::bridge::each_fact(&f, &mut |rel, _| {
            if rel == "step_alias" {
                alias += 1;
            }
        });
        alias
    });
    assert_eq!(alias, n as usize);
    assert!(took.as_secs_f64() < 1.0, "the step facts took {took:?}");
}

/// Functions that call each other more than once and give their function values
/// on, in other places. The walk of the operations that such a call can
/// perform followed each chain of calls (`7^8` chains here, more than a
/// minute). Now it has a limit (`HOOK_WALKS` of `factgen::frames`). Bound 10 s,
/// in a release build.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn calls_with_swapped_function_values_check_quickly() {
    let src = "fn a(f: fn(), h: fn(), n: u64) {
    if n > 0 { a(h, h, n - 1); b(f, h, n - 1); b(f, f, n - 1) }
}
fn b(f: fn(), h: fn(), n: u64) {
    if n > 0 { a(h, h, n - 1); b(f, f, n - 1); b(f, f, n - 1); b(h, f, n - 1) }
}
fn main() { a(|| print(1), || print(3), 3) }
";
    let start = Instant::now();
    let c = check_source("swap.wf", src, Options::default());
    let took = start.elapsed();
    assert!(c.ok());
    assert!(took.as_secs() < 10, "the check took {took:?}");
}

/// Enums whose variants share a part: `enum E1 { A(E0), B(E0) }`. A walk over
/// the parts of the last type followed each way to the first one (`2^40`
/// ways here; hole hunt round 31, review of PR 432). Bound 10 s, in a release
/// build.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn types_that_share_parts_check_quickly() {
    for first in ["&u64", "fn()", "(fn(), &u64)"] {
        let mut src = format!("enum E0 {{ A0({first}), B0({first}) }}\n");
        for i in 1..40 {
            let j = i - 1;
            let _ = writeln!(src, "enum E{i} {{ A{i}(E{j}), B{i}(E{j}) }}");
        }
        src.push_str("fn g(e: &E39) { print(1) }\nfn f(e: &E39) { g(e) }\n");
        src.push_str("fn main() { print(1) }\n");
        let start = Instant::now();
        let c = check_source("parts.wf", &src, Options::default());
        let took = start.elapsed();
        assert!(c.ok(), "{first}");
        assert!(took.as_secs() < 10, "{first}: the check took {took:?}");
    }
}

/// A closure that a function makes has a handler, and the code there gives a
/// closure to an operation that stores it. The places of two captures were
/// mixed, so a path of one capture went below the other one
/// (`h.l.l.l`), and the check did not end (hole hunt round 41). Bound 10 s,
/// in a release build.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn stores_through_two_captures_check_quickly() {
    let head = "struct B { l: Vec<fn()>, n: u64 }
effect E { fn put(l: &Vec<fn()>, a: fn()) }
fn wrap(f: fn()) -> fn() { || f() }
";
    for made in [
        "{ let q = &x[0]; || print(q) }",
        "wrap(|| print(x[0]))",
        "|| ()",
    ] {
        let src = format!(
            "{head}fn mg(h: &B) -> fn() {{ || {{ handle E {{ fn put(l, a) {{ l.push(a); resume(()) }} }} in {{
        let c = wrap(|| {{ let x: Vec<u64> = [5]; put(&h.l, {made}) }}); c()
    }} }} }}
fn main() {{ let h = B {{ l: [|| ()], n: 1 }}; let g = mg(&h); g(); let j = h.l[0]; j() }}
"
        );
        let start = Instant::now();
        let _ = check_source("captures.wf", &src, Options::default());
        let took = start.elapsed();
        assert!(took.as_secs() < 10, "{made}: the check took {took:?}");
    }
}

/// Structs nested `depth` levels deep, each with `width` fields of the
/// struct of the level below. The lowest struct holds a linear value and a
/// function value. A function that nobody calls takes the top struct.
fn wide_parts(depth: usize, width: usize) -> String {
    let mut s = String::from(
        "linear struct T { id: u64 }\nfn close(t: T) { let T(id) = t }\n\
         struct S0 { t: T, f: fn() }\n",
    );
    for d in 1..=depth {
        let fields: Vec<String> = (0..width).map(|i| format!("f{i}: S{}", d - 1)).collect();
        let _ = writeln!(s, "struct S{d} {{ {} }}", fields.join(", "));
    }
    let _ = writeln!(s, "fn unused(p: S{depth}) {{ }}   //~ W0601");
    s
}

/// The value of a parameter has a part for each field only up to a total
/// number of parts. So a parameter of a type with 8 levels of 8 fields
/// (16 777 216 parts) checks fast, and its value is still linear.
#[test]
fn a_parameter_with_many_parts_checks_fast() {
    let src = wide_parts(8, 8);
    let start = Instant::now();
    let c = check_source("wide.wf", &src, Options::default());
    let time = start.elapsed();
    assert!(time < Duration::from_secs(20), "{time:?}");
    let codes: Vec<String> = c.diags.iter().map(|d| format!("{:?}", d.code)).collect();
    assert_eq!(codes, ["W0601"], "{:?}", c.diags);
}

/// `depth` nested `handle`s of the effects `E0` to `E<depth - 1>`. The clause
/// of `E<i>` performs each operation of the handlers outside it `m` times, then
/// resumes. The handled body performs each operation once, and a mutation
/// after each perform invalidates the reference that the clause uses after its
/// `resume` (track P, `nestperf/gen4.py` with no loop).
fn nested_clauses(depth: usize, m: usize) -> String {
    let mut s = String::from("fn show(x: &u64) { print(x) }\nfn apply(f: fn()) { f() }\n");
    for i in 0..depth {
        let _ = writeln!(s, "effect E{i} {{ fn e{i}(x: &u64) }}");
    }
    s.push_str(
        "fn case(c: bool) {\n let v: Vec<u64> = [1, 2]\n let w: Vec<u64> = [3]\n let r = &v[0]\n",
    );
    for i in 0..depth {
        let mut outer = String::new();
        for j in 0..i {
            let _ = write!(outer, "e{j}(&v[0]); ");
        }
        let calls = outer.repeat(m);
        let _ = writeln!(
            s,
            " handle E{i} {{ fn e{i}(x) {{ {calls}resume(()); show(x); () }} }} in {{"
        );
    }
    for i in 0..depth {
        let _ = writeln!(
            s,
            "  e{i}(r); r = &w[0]; if c {{ v.clear() }} else {{ show(r) }}"
        );
    }
    s.push_str(&" (); }\n".repeat(depth));
    s.push_str(" show(r)\n}\nfn main() { case(true); case(false) }\n");
    s
}

/// The errors of [`nested_clauses`]: the use of `x` after the `resume` in each
/// clause but the first one, and each use of `r` after a mutation (W0301).
fn nested_clause_errors(depth: usize, m: usize) {
    let src = nested_clauses(depth, m);
    let c = check_source("nested.wf", &src, Options::default());
    let codes: Vec<String> = c.diags.iter().map(|d| format!("{:?}", d.code)).collect();
    assert_eq!(codes, vec!["W0301"; 2 * depth - 1], "{:?}", c.diags);
}

/// [`nested_clauses`] with 4 levels and 16 performs of each outer operation in
/// each clause checks in time. A perform runs the code of its clause, and the
/// code of the clause runs the clauses outside it: so the number of runs grows
/// with `(m + 1)` to the power `depth - 1` (4913 runs). The rows of each run
/// go to the run nodes of the clause around it, so the rows of a clause have
/// the same use many times. Each use of the rows searched all the rows of the
/// clause (`exposed`) and had a copy of all its places: 5.6 s and 1.5 GB in a
/// release build, and with 24 performs more memory than the machine had. Now
/// the search runs one time for each variable and the uses share their places:
/// 1.3 s and 60 MB on a loaded machine (load 10 on 4 processors). The bound is
/// about two times that (see [`many_locals_check_in_time`]). The number of
/// runs of the clauses is the same: each perform has its own state.
#[test]
#[cfg_attr(debug_assertions, ignore = "a time bound needs a release build")]
fn nested_clauses_check_in_time() {
    let ((), time) = least_time(|| nested_clause_errors(4, 16));
    eprintln!("nested clauses: {time:?}");
    assert!(time < Duration::from_secs(2), "{time:?}");
}

/// [`nested_clauses`], smaller, gives the same errors in a debug build, with
/// no clock.
#[test]
fn nested_clauses_check() {
    nested_clause_errors(3, 4);
}
