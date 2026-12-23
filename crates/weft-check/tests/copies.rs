//! The row form of the facts (`FnFacts::rows`) and the verified copies of
//! `weft_verified::copies` on the corpus (track P, "Fact copies as built"
//! in `docs/plan/core-ir.md` 6).
//!
//! `FnFacts::rows` is the verified `weft_verified::tables::fact_rows` of the
//! tables of the facts (`FnFacts::tables`: each relation is the field of
//! `FnFacts` with the same name). This test compares its rows with the
//! input facts of the Datalog spec (`bridge::each_fact`, which is glue too
//! and reads the same fields), relation by relation, for the facts of each
//! component before and after the prune step. Mutations drop or add a row
//! of the row form, and the comparison finds each one. The verified copies
//! (`fact_graph`, `flow_facts`, `body_map`) must exist for each component.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use weft_check::bridge::{each_fact, Arg};
use weft_check::check_source;
use weft_facts::FnFacts;
use weft_sema::Options;
use weft_verified::copies::FactRows;

/// The facts as text, for each relation: the sorted list of the argument
/// lists.
type Text = BTreeMap<String, Vec<Vec<String>>>;

/// The relations that the row form has.
const RELATIONS: &[&str] = &[
    "place",
    "parent",
    "wildcard",
    "one_place",
    "linear",
    "has_on_abort",
    "once_var",
    "immovable",
    "cfg_edge",
    "points_into",
    "mutates_at",
    "performs_at",
    "performs_once_at",
    "footprint",
    "rebound_at",
    "uses",
    "moved_at",
    "scope_end",
    "overwrites",
    "unset_at",
    "empty_at",
    "unwound_at",
    "owner",
    "moved_part",
    "rest_linear",
    "renews_at",
    "releases_at",
    "spared_at",
    "resumes_at",
    "spawned_at",
    "captures",
    "lends_mut",
    "writes_via",
    "call_arg",
    "may_abort",
    "multi_at",
    "clause_multi",
    "body_multi",
];

/// The input facts of the spec of the relations of the row form.
fn spec_text(f: &FnFacts) -> Text {
    let mut out = Text::new();
    each_fact(f, &mut |rel, args| {
        if RELATIONS.contains(&rel) {
            let args = args
                .iter()
                .map(|a| match a {
                    Arg::Sym(s) => s.clone(),
                    Arg::Int(i) => i.to_string(),
                })
                .collect();
            out.entry(rel.to_string()).or_default().push(args);
        }
    });
    for v in out.values_mut() {
        v.sort();
    }
    out
}

/// The rows of the row form as text, with the prefixes of the ids.
fn rows_text(r: &FactRows) -> Text {
    let mut out = Text::new();
    let mut put = |rel: &str, args: Vec<String>| {
        out.entry(rel.to_string()).or_default().push(args);
    };
    for (i, p) in r.places.iter().enumerate() {
        put("place", vec![format!("p{i}")]);
        if let Some(q) = p.parent {
            put("parent", vec![format!("p{i}"), format!("p{q}")]);
        }
        if p.wildcard {
            put("wildcard", vec![format!("p{i}")]);
        }
        if p.one_place {
            put("one_place", vec![format!("p{i}")]);
        }
    }
    for (rel, col) in [
        ("linear", &r.linear),
        ("has_on_abort", &r.has_on_abort),
        ("once_var", &r.once),
        ("immovable", &r.immovable),
    ] {
        for (i, _) in col.iter().enumerate().filter(|(_, &b)| b) {
            put(rel, vec![format!("v{i}")]);
        }
    }
    for (rel, a, b, rows) in [
        ("cfg_edge", "n", "n", &r.cfg_edge),
        ("points_into", "v", "p", &r.points_into),
        ("mutates_at", "n", "p", &r.mutates_at),
        ("performs_at", "n", "c", &r.performs_at),
        ("performs_once_at", "n", "c", &r.performs_once_at),
        ("footprint", "c", "p", &r.footprint),
        ("rebound_at", "v", "n", &r.rebound_at),
        ("uses", "v", "n", &r.uses),
        ("moved_at", "v", "n", &r.moved_at),
        ("scope_end", "v", "n", &r.scope_end),
        ("overwrites", "v", "n", &r.overwrites),
        ("unset_at", "v", "n", &r.unset_at),
        ("empty_at", "v", "n", &r.empty_at),
        ("unwound_at", "v", "n", &r.unwound_at),
        ("owner", "p", "v", &r.owner),
        ("moved_part", "p", "n", &r.moved_part),
        ("rest_linear", "v", "n", &r.rest_linear),
        ("renews_at", "v", "n", &r.renews_at),
        ("releases_at", "n", "p", &r.releases_at),
        ("spared_at", "v", "n", &r.spared_at),
        ("resumes_at", "n", "c", &r.resumes_at),
        ("spawned_at", "t", "n", &r.spawned_at),
        ("captures", "t", "v", &r.captures),
        ("lends_mut", "n", "p", &r.lends_mut),
        ("writes_via", "n", "v", &r.writes_via),
    ] {
        for &(x, y) in rows {
            put(rel, vec![format!("{a}{x}"), format!("{b}{y}")]);
        }
    }
    for &(p, a, i) in &r.call_arg {
        put(
            "call_arg",
            vec![format!("n{p}"), format!("p{a}"), i.to_string()],
        );
    }
    for (rel, a, items) in [
        ("may_abort", "n", &r.may_abort),
        ("multi_at", "n", &r.multi_at),
        ("clause_multi", "c", &r.clause_multi),
        ("body_multi", "c", &r.body_multi),
    ] {
        for &x in items {
            put(rel, vec![format!("{a}{x}")]);
        }
    }
    for v in out.values_mut() {
        v.sort();
    }
    out
}

/// The row form of `f` says the same as the input facts of the spec: the
/// same rows for each relation, and the places, counts and flag lists of
/// `f`.
fn same(f: &FnFacts, r: &FactRows) -> bool {
    let shape = r.nodes == f.nodes.len()
        && r.vars == f.vars.len()
        && r.roots == f.roots.len()
        && r.tasks == f.tasks.len()
        && r.caps == f.caps as usize
        && r.linear.len() == f.vars.len()
        && r.has_on_abort.len() == f.vars.len()
        && r.once.len() == f.vars.len()
        && r.immovable.len() == f.vars.len()
        && r.places.len() == f.places.len()
        && r.places
            .iter()
            .zip(&f.places)
            .all(|(a, b)| a.root == b.root.index() && a.steps == b.steps);
    shape && rows_text(r) == spec_text(f)
}

/// A mutation of the row form: it drops the last row of a relation, or it
/// adds a new row (the last row with its last index plus one). `None` if
/// the relation has no row.
fn mutate(r: &mut FactRows, k: usize, add: bool) -> Option<()> {
    fn two(v: &mut Vec<(usize, usize)>, add: bool) -> Option<()> {
        let (a, b) = *v.last()?;
        if add {
            v.push((a, b + 1));
        } else {
            v.pop();
        }
        Some(())
    }
    fn one(v: &mut Vec<usize>, add: bool) -> Option<()> {
        let a = *v.last()?;
        if add {
            v.push(a + 1);
        } else {
            v.pop();
        }
        Some(())
    }
    match k {
        0 => two(&mut r.cfg_edge, add),
        1 => two(&mut r.uses, add),
        2 => two(&mut r.rebound_at, add),
        3 => two(&mut r.points_into, add),
        4 => two(&mut r.moved_at, add),
        5 => two(&mut r.scope_end, add),
        6 => one(&mut r.may_abort, add),
        7 => two(&mut r.owner, add),
        _ => None,
    }
}

/// The names of the relations of [`mutate`].
const MUTATED: [&str; 8] = [
    "cfg_edge",
    "uses",
    "rebound_at",
    "points_into",
    "moved_at",
    "scope_end",
    "may_abort",
    "owner",
];

#[test]
fn the_row_form_is_the_input_facts_of_the_spec_and_the_copies_exist() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let mut seen = 0usize;
    let mut maps = 0usize;
    // (made, caught) for each mutated relation, drop and add.
    let mut caught = [[(0usize, 0usize); 2]; MUTATED.len()];
    let mut failures = Vec::new();
    for path in paths {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let c = check_source(&name, &src, Options::from_markers(&src));
        if !c
            .analysis
            .ir_scope
            .as_ref()
            .is_some_and(weft_sema::Scope::in_scope)
        {
            continue;
        }
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, comps) = weft_sema::factgen::full_components(&c.analysis, built);
        let Ok(comps) = comps else {
            continue;
        };
        for comp in &comps {
            let mut pruned = comp.facts.clone();
            weft_sema::factgen::prune::prune(&mut pruned);
            for (when, f) in [("before", &comp.facts), ("after", &pruned)] {
                seen += 1;
                let at = format!("{name}: `{}` ({when} the prune step)", f.name);
                let r = f.rows();
                if !same(f, &r) {
                    failures.push(format!("{at}: the rows differ from the facts of the spec"));
                }
                let Ok(gen) = weft_check::invalidated_at(f) else {
                    failures.push(format!("{at}: the facts are not well formed"));
                    continue;
                };
                let graph = weft_check::proof::fact_graph(f, &gen);
                if graph.is_none() {
                    failures.push(format!("{at}: no copy fact_graph"));
                }
                if weft_check::proof::flow_facts(f).is_none() {
                    failures.push(format!("{at}: no copy flow_facts"));
                }
                if let (Some(graph), "before") = (&graph, when) {
                    if let Ok(ms) = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) {
                        for one in &ms {
                            maps += 1;
                            if weft_sema::factgen::embed::refinement(graph, one).is_none() {
                                failures.push(format!("{at}: no copy body_map"));
                            }
                        }
                    }
                }
                for (k, row) in caught.iter_mut().enumerate() {
                    for (add, slot) in row.iter_mut().enumerate() {
                        let mut m = f.rows();
                        if mutate(&mut m, k, add == 1).is_some() {
                            slot.0 += 1;
                            slot.1 += usize::from(!same(f, &m));
                        }
                    }
                }
            }
        }
    }
    eprintln!("copies: {seen} fact sets, {maps} body maps");
    for (k, row) in caught.iter().enumerate() {
        eprintln!(
            "  {}: {} of {} dropped rows caught, {} of {} added rows caught",
            MUTATED[k], row[0].1, row[0].0, row[1].1, row[1].0
        );
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(seen > 6000, "too few fact sets: {seen}");
    for (k, row) in caught.iter().enumerate() {
        for &(made, found) in row {
            assert!(made > 0, "no mutation of {}", MUTATED[k]);
            assert_eq!(made, found, "a mutation of {} is not caught", MUTATED[k]);
        }
    }
}
