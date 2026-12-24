//! Runs the Datalog specification (`spec/weft.dl`) on the facts.
//!
//! This is the reference semantics. The production checker must give the same
//! [`Violations`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::OnceLock;

use weft_datalog::{
    evaluate, parse_program_named, Database, Derivation, EvalOptions, Output, Premise, Program,
    Reason, Value,
};
use weft_facts::{FnFacts, HandlerId, NodeId, PlaceId, TaskId, VarId, Violations};
use weft_verified::input_facts;

/// The source of the specification.
pub const SPEC_SRC: &str = include_str!("../../../spec/weft.dl");

/// Returns the parsed specification. The first call parses it, and later
/// calls use that result.
///
/// # Panics
///
/// Panics if `spec/weft.dl` does not parse. The file is part of this crate
/// (`include_str!`), and a test parses it, so this cannot happen in a build
/// that passed its tests.
pub fn spec() -> &'static Program {
    static SPEC: OnceLock<Program> = OnceLock::new();
    SPEC.get_or_init(|| match parse_program_named("spec/weft.dl", SPEC_SRC) {
        Ok(p) => p,
        Err(e) => panic!("spec/weft.dl does not parse: {e}"),
    })
}

/// Why the spec gives no violations for a body.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SpecError {
    /// The Datalog engine failed.
    #[error("the spec does not evaluate: {0}")]
    Eval(#[from] weft_datalog::Error),
    /// A violation fact has a value that is not an id of the facts.
    #[error("the spec derives `{0}`, and a value in it is not an id of the facts")]
    BadTuple(String),
    /// A rule of the spec has no probe for the evidence (`crate::evidence`).
    #[error("the evidence probes do not work: {0}")]
    Probes(String),
}

/// One argument of an input fact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    /// A symbol, such as `n3` or `Log`.
    Sym(String),
    /// An integer.
    Int(i64),
}

/// Calls `emit` once for each input fact of one function.
///
/// The facts come from the tables (`FnFacts::tables`) and the tables of the
/// effect names (`FnFacts::eff_tables`): the values that the verified checks
/// read. Each relation of the tables is a list, and its name is the name of
/// its field (`stringify!`). The facts of the places come from the verified
/// `input_facts::place_facts` and `input_facts::step_pairs`, and
/// `fork_task(T)` from the verified `tables::task_flags`. Each of these has
/// an exact postcondition (`s_place_facts`, `s_step_pairs`,
/// `s_task_flags`).
pub fn each_fact(f: &FnFacts, emit: &mut dyn FnMut(&str, &[Arg])) {
    let t = f.tables();
    let e = f.eff_tables();
    let s = |x: &dyn std::fmt::Display| Arg::Sym(x.to_string());
    let int = |i: &u32| Arg::Int(i64::from(*i));
    let place = |i: usize| s(&PlaceId(u32::try_from(i).unwrap_or(0)));
    let facts = input_facts::place_facts(&t);
    for (i, (p, pf)) in t.places.iter().zip(&facts).enumerate() {
        let id = place(i);
        emit("place", std::slice::from_ref(&id));
        if let Some(q) = p.parent {
            emit("parent", &[id.clone(), s(&q)]);
        }
        for (flag, name) in [
            (pf.unstable, "unstable"),
            (pf.wildcard, "wildcard"),
            (pf.one_place, "one_place"),
            (pf.param_rooted, "param_rooted"),
        ] {
            if flag {
                emit(name, std::slice::from_ref(&id));
            }
        }
    }
    // The facts come in the order of root, depth and place.
    let mut pairs = input_facts::step_pairs(&t);
    pairs.sort_unstable_by_key(|x| {
        let p = t.places.get(x.a);
        (p.map(|p| p.root), p.map(|p| p.steps.len()), x.a, x.b)
    });
    for x in pairs {
        if x.alias {
            emit("step_alias", &[place(x.a), place(x.b)]);
        }
        if x.within {
            emit("step_within", &[place(x.a), place(x.b)]);
        }
    }
    // The relations of the tables: the name of each is its field.
    macro_rules! rel1 {
        ($($name:ident),*) => {$(
            for a in t.$name {
                emit(stringify!($name), &[s(a)]);
            }
        )*};
    }
    macro_rules! rel2 {
        ($($name:ident),*) => {$(
            for (a, b) in t.$name {
                emit(stringify!($name), &[s(a), s(b)]);
            }
        )*};
    }
    rel2!(
        cfg_edge,
        points_into,
        mutates_at,
        reads_at,
        performs_at,
        performs_once_at,
        footprint,
        rebound_at,
        uses,
        moved_at,
        scope_end,
        overwrites,
        unset_at,
        empty_at,
        unwound_at,
        owner,
        moved_part,
        rest_linear,
        renews_at,
        releases_at,
        spared_at,
        spawned_at,
        joined_at,
        task_reads,
        task_writes,
        captures,
        mut_through,
        kept,
        spawns_in,
        lends_mut,
        writes_via
    );
    for (a, b) in e.escapes_at {
        emit("escapes_at", &[s(a), s(b)]);
    }
    rel1!(may_abort, multi_at, clause_multi, body_multi);
    rel2!(resumes_at);
    for (h, x) in e.clause_performs {
        emit("clause_performs", &[s(h), s(x)]);
    }
    rel1!(declared_mut);
    for x in e.declared_effect {
        emit("declared_effect", &[s(x)]);
    }
    rel1!(shared_root);
    for (i, v) in t.vars.iter().enumerate() {
        let id = s(&VarId(u32::try_from(i).unwrap_or(0)));
        for (flag, name) in [
            (v.linear, "linear"),
            (v.has_on_abort, "has_on_abort"),
            (v.once, "once_var"),
            (v.immovable, "immovable"),
            (v.nonportable, "nonportable"),
            (v.uniq, "uniq"),
        ] {
            if flag {
                emit(name, std::slice::from_ref(&id));
            }
        }
    }
    let flags = weft_verified::tables::task_flags(&t);
    for (i, fork) in flags.fork.iter().enumerate() {
        let id = s(&TaskId(u32::try_from(i).unwrap_or(0)));
        emit("task", std::slice::from_ref(&id));
        if *fork {
            emit("fork_task", &[id]);
        }
    }
    rel1!(opaque);
    macro_rules! rel3 {
        ($($name:ident),*) => {$(
            for (p, m, i) in t.$name {
                emit(stringify!($name), &[s(p), s(m), int(i)]);
            }
        )*};
    }
    rel3!(call_mut, call_arg);
    macro_rules! rel_int_mid {
        ($($name:ident),*) => {$(
            for (p, i, a) in t.$name {
                emit(stringify!($name), &[s(p), int(i), s(a)]);
            }
        )*};
    }
    rel_int_mid!(arg_at, param_in);
    macro_rules! rel_int {
        ($($name:ident),*) => {$(
            for (p, i) in t.$name {
                emit(stringify!($name), &[s(p), int(i)]);
            }
        )*};
    }
    rel_int!(uniq_param, arg_aliased);
    for (rel, v) in [
        ("fn_arg_effect", e.fn_arg_effect),
        ("param_effect", e.param_effect),
        ("fn_flow_effect", e.fn_flow_effect),
        ("flow_effect", e.flow_effect),
    ] {
        for (p, i, x) in v {
            emit(rel, &[s(p), int(i), s(x)]);
        }
    }
    for n in e.sim_run_at {
        emit("sim_run_at", &[s(n)]);
    }
    rel2!(ref_at, ref_in);
    for x in e.std_effects {
        emit("std_effect", &[s(x)]);
    }
    if e.has_signature {
        emit("has_signature", &[]);
    }
    for (flag, name) in [
        (e.library, "library"),
        (e.started, "started"),
        (e.no_runtime, "no_runtime"),
    ] {
        if flag {
            emit(name, &[]);
        }
    }
    for (i, h) in e.handlers.iter().enumerate() {
        let id = s(&HandlerId(u32::try_from(i).unwrap_or(0)));
        emit("handler", &[id.clone(), s(&h.effect)]);
        if h.sim_root {
            emit("sim_root", &[id]);
        }
    }
}

/// Builds the input database of one function.
pub fn database(f: &FnFacts) -> Database {
    let mut db = Database::new();
    each_fact(f, &mut |rel, args| {
        let vals: Vec<Value> = args
            .iter()
            .map(|a| match a {
                Arg::Sym(t) => db.sym(t),
                Arg::Int(i) => Value::Int(*i),
            })
            .collect();
        db.insert(rel, vals);
    });
    db
}

/// Writes the input facts of one function in Datalog syntax.
pub fn facts_text(f: &FnFacts) -> String {
    let mut out = format!("// facts of `{}`\n", f.name);
    each_fact(f, &mut |rel, args| {
        let a: Vec<String> = args
            .iter()
            .map(|a| match a {
                Arg::Sym(t)
                    if t.chars().next().is_some_and(|c| c.is_ascii_lowercase())
                        && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') =>
                {
                    t.clone()
                }
                Arg::Sym(t) => format!("{t:?}"),
                Arg::Int(i) => i.to_string(),
            })
            .collect();
        let _ = writeln!(out, "{rel}({}).", a.join(", "));
    });
    out
}

/// The tuples that the spec derives on the facts of one function (`weft facts
/// --model`): each tuple of a relation that a rule of the spec defines, in Datalog
/// syntax, sorted, after the line `// model`.
///
/// # Errors
///
/// The error of the Datalog engine.
pub fn model_text(f: &FnFacts) -> Result<String, weft_datalog::Error> {
    let out = evaluate_spec(f, false)?;
    let defined = spec().relations_defined();
    let mut lines = Vec::new();
    for rel in out.relations() {
        if !defined.contains(rel) {
            continue;
        }
        for t in out.tuples(rel) {
            lines.push(format!("{}.", out.display_tuple(rel, &t)));
        }
    }
    lines.sort();
    let mut text = String::from("// model\n");
    for l in lines {
        text.push_str(&l);
        text.push('\n');
    }
    Ok(text)
}

/// Evaluates the spec on one function.
pub fn evaluate_spec(f: &FnFacts, provenance: bool) -> Result<Output, weft_datalog::Error> {
    evaluate(spec(), database(f), EvalOptions { provenance })
}

/// Returns the text of a symbol, without Datalog quotes.
fn raw(out: &Output, v: Value) -> String {
    let t = out.display_value(v);
    t.strip_prefix('"')
        .and_then(|x| x.strip_suffix('"'))
        .map_or_else(
            || t.clone(),
            |inner| inner.replace("\\\"", "\"").replace("\\\\", "\\"),
        )
}

fn parse_id(out: &Output, v: Value, prefix: char) -> Option<u32> {
    let text = raw(out, v);
    text.strip_prefix(prefix)?.parse().ok()
}

/// Reads an index, such as the parameter index of `arg_outside(P, I, A)`.
fn parse_index(v: Value) -> Option<u32> {
    match v {
        Value::Int(i) => u32::try_from(i).ok(),
        Value::Sym(_) => None,
    }
}

/// Reads one violation relation. Each tuple must parse.
fn read<T: Ord>(
    out: &Output,
    rel: &str,
    parse: impl Fn(&[Value]) -> Option<T>,
) -> Result<BTreeSet<T>, SpecError> {
    out.tuples(rel)
        .iter()
        .map(|t| parse(t).ok_or_else(|| SpecError::BadTuple(out.display_tuple(rel, t))))
        .collect()
}

/// Reads the violation relations from a spec result.
///
/// # Errors
///
/// Returns [`SpecError::BadTuple`] if a violation fact has a value that is not
/// an id of the facts. The result would hide a disagreement.
pub fn violations(out: &Output) -> Result<Violations, SpecError> {
    let n = |x| parse_id(out, x, 'n').map(NodeId);
    let var = |x| parse_id(out, x, 'v').map(VarId);
    let pl = |x| parse_id(out, x, 'p').map(PlaceId);
    let t = |x| parse_id(out, x, 't').map(TaskId);
    let vn = |tu: &[Value]| match *tu {
        [a, b] => Some((var(a)?, n(b)?)),
        _ => None,
    };
    let np = |tu: &[Value]| match *tu {
        [a, b] => Some((n(a)?, pl(b)?)),
        _ => None,
    };
    let tv = |tu: &[Value]| match *tu {
        [a, b] => Some((t(a)?, var(b)?)),
        _ => None,
    };
    let ne = |tu: &[Value]| match *tu {
        [a, e] => Some((n(a)?, raw(out, e))),
        _ => None,
    };
    Ok(Violations {
        error: read(out, "error", vn)?,
        use_after_move: read(out, "use_after_move", vn)?,
        use_before_set: read(out, "use_before_set", vn)?,
        moved_immovable: read(out, "moved_immovable", vn)?,
        unconsumed: read(out, "unconsumed", vn)?,
        overwritten: read(out, "overwritten", vn)?,
        abort_unhandled: read(out, "abort_unhandled", vn)?,
        live_across_multi: read(out, "live_across_multi", vn)?,
        unauthorized_mut: read(out, "unauthorized_mut", np)?,
        unauthorized_effect: read(out, "unauthorized_effect", ne)?,
        shared_mutation: read(out, "shared_mutation", np)?,
        alias_conflict: read(out, "alias_conflict", |tu| match *tu {
            [a, m, p] => Some((n(a)?, pl(m)?, pl(p)?)),
            _ => None,
        })?,
        task_conflict: read(out, "task_conflict", |tu| match *tu {
            [a, b] => Some((t(a)?, n(b)?)),
            _ => None,
        })?,
        nonportable_capture: read(out, "nonportable_capture", tv)?,
        shared_mut_capture: read(out, "shared_mut_capture", tv)?,
        root_handler_in_lib: read(out, "root_handler_in_lib", |tu| match *tu {
            [h] => parse_id(out, h, 'h').map(HandlerId),
            _ => None,
        })?,
        arg_outside: read(out, "arg_outside", |tu| match *tu {
            [a, i, p] => Some((n(a)?, parse_index(i)?, pl(p)?)),
            _ => None,
        })?,
        ref_outside: read(out, "ref_outside", np)?,
        not_uniq: read(out, "not_uniq", |tu| match *tu {
            [a, i] => Some((n(a)?, parse_index(i)?)),
            _ => None,
        })?,
        arg_effect_outside: read(out, "arg_effect_outside", |tu| match *tu {
            [a, i, e] => Some((n(a)?, parse_index(i)?, raw(out, e))),
            _ => None,
        })?,
        flow_effect_outside: read(out, "flow_effect_outside", |tu| match *tu {
            [a, i, e] => Some((n(a)?, parse_index(i)?, raw(out, e))),
            _ => None,
        })?,
        sim_in_lib: read(out, "sim_in_lib", |tu| match *tu {
            [a] => n(a),
            _ => None,
        })?,
        unhandled_effect: read(out, "unhandled_effect", ne)?,
        embedded_effect: read(out, "embedded_effect", ne)?,
        stealable: read(out, "stealable", |tu| match *tu {
            [a] => t(a),
            _ => None,
        })?,
    })
}

/// Runs the spec and returns its violations.
///
/// # Errors
///
/// Returns the error of the Datalog engine, or a violation fact that does not
/// parse.
pub fn check_spec(f: &FnFacts) -> Result<Violations, SpecError> {
    violations(&evaluate_spec(f, false)?)
}

/// Renders a derivation with source names: `v1` becomes `first`, `p3` becomes
/// `world.entities[]`, and `n4` becomes `n4@line`.
pub fn render_derivation(d: &Derivation, f: &FnFacts, line_of: &dyn Fn(u32) -> usize) -> String {
    let mut out = String::new();
    render(d, f, line_of, &mut out);
    out
}

fn rename(text: &str, f: &FnFacts, line_of: &dyn Fn(u32) -> usize) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        let name = rename_word(word, f, line_of);
        out.push_str(&name);
        word.clear();
    };
    for ch in text.chars() {
        if ch.is_alphanumeric() || ch == '_' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out);
            out.push(ch);
        }
    }
    flush(&mut word, &mut out);
    out
}

fn rename_word(w: &str, f: &FnFacts, line_of: &dyn Fn(u32) -> usize) -> String {
    let (head, rest) = w.split_at(w.chars().next().map_or(0, char::len_utf8));
    let Ok(i) = rest.parse::<usize>() else {
        return w.to_string();
    };
    match head {
        "v" if i < f.vars.len() => format!("`{}`", f.vars[i].name),
        "p" if i < f.places.len() => format!(
            "`{}`",
            f.shown(PlaceId(u32::try_from(i).unwrap_or(u32::MAX)))
        ),
        "n" if i < f.nodes.len() => format!(
            "{}@line{}",
            f.nodes[i].label.replace(' ', "_"),
            line_of(f.nodes[i].span.lo)
        ),
        _ => w.to_string(),
    }
}

/// The deepest indent of a rendered derivation, in levels. A deeper line
/// keeps this indent.
pub const MAX_INDENT: usize = 32;

/// The renderer folds a chain that has more steps than this.
pub const CHAIN_FOLD: usize = 8;

/// The steps that the renderer shows at each end of a folded chain.
pub const CHAIN_KEEP: usize = 3;

/// What the renderer does at the next step of a chain.
#[derive(Clone, Copy)]
enum Chain<'a> {
    /// The node starts a chain: measure it first.
    Start,
    /// Show each step: the chain is short, or this is its end.
    Show,
    /// Show `left` more steps, then skip `skipped` steps to `tail`.
    Fold {
        left: usize,
        skipped: usize,
        tail: &'a Derivation,
    },
}

/// One unit of work of the renderer.
enum Item<'a> {
    /// A derivation node at a depth.
    Node(&'a Derivation, usize, Chain<'a>),
    /// A line of text at a depth.
    Line(usize, String),
}

/// Returns the component of each relation of the spec, as an index into
/// [`Program::components`]. Two relations have the same component when each
/// depends on the other, for example `live_in` and `live_out`.
fn spec_components() -> &'static BTreeMap<String, usize> {
    static COMPONENTS: OnceLock<BTreeMap<String, usize>> = OnceLock::new();
    COMPONENTS.get_or_init(|| {
        let comps = spec().components().unwrap_or_default();
        let mut map = BTreeMap::new();
        for (i, comp) in comps.into_iter().enumerate() {
            for relation in comp {
                map.insert(relation, i);
            }
        }
        map
    })
}

/// Returns true if a chain can go from a fact of relation `a` to a premise
/// of relation `b`: the relations are equal, or they depend on each other in
/// the spec.
fn same_chain(a: &str, b: &str) -> bool {
    let comps = spec_components();
    a == b || comps.get(a).is_some_and(|ca| comps.get(b) == Some(ca))
}

/// Returns the next step of the chain of `d`: its first derived premise of
/// the same relation, or of a relation that depends on the relation of `d`.
fn chain_child(d: &Derivation) -> Option<&Derivation> {
    d.premises().iter().find_map(|p| match p {
        Premise::Derived(c) if same_chain(&d.fact.relation, &c.fact.relation) => Some(c),
        _ => None,
    })
}

/// Names the relations of the chain steps from `from` up to `to`, each one
/// time, in the order of the chain. For example: `` `invalid` ``.
fn chain_relations(from: &Derivation, to: &Derivation) -> String {
    let mut names: Vec<&str> = Vec::new();
    let mut cur = Some(from);
    while let Some(d) = cur.filter(|d| !std::ptr::eq(*d, to)) {
        if !names.contains(&d.fact.relation.as_str()) {
            names.push(&d.fact.relation);
        }
        cur = chain_child(d);
    }
    let quoted: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    quoted.join(", ")
}

/// Measures the chain that starts at `d`, and decides if the renderer folds it.
fn measure(d: &Derivation) -> Chain<'_> {
    let mut steps = vec![d];
    let mut cur = d;
    while let Some(c) = chain_child(cur) {
        steps.push(c);
        cur = c;
    }
    let n = steps.len();
    match steps.get(n.saturating_sub(CHAIN_KEEP)) {
        Some(&tail) if n > CHAIN_FOLD => Chain::Fold {
            left: CHAIN_KEEP - 1,
            skipped: n - 2 * CHAIN_KEEP,
            tail,
        },
        _ => Chain::Show,
    }
}

/// Writes the indent of one line.
fn indent(out: &mut String, depth: usize) {
    let _ = write!(out, "{:w$}", "", w = 2 * depth.min(MAX_INDENT));
}

/// Writes the tree with a stack, not with recursion, so a deep derivation does
/// not overflow the stack. Each line is one node. A child is two spaces deeper
/// than its parent, up to [`MAX_INDENT`] levels.
///
/// A chain is a path of derived premises whose relations depend on each
/// other, for example `invalid` after `invalid`, or `live_out` and `live_in`
/// in turn. The renderer folds a chain that has more than [`CHAIN_FOLD`]
/// steps. It shows the first and the last [`CHAIN_KEEP`] steps, and one line
/// for the steps between them.
fn render(d: &Derivation, f: &FnFacts, line_of: &dyn Fn(u32) -> usize, out: &mut String) {
    let mut stack = vec![Item::Node(d, 0, Chain::Start)];
    while let Some(item) = stack.pop() {
        let (d, depth, chain) = match item {
            Item::Line(depth, text) => {
                indent(out, depth);
                out.push_str(&text);
                out.push('\n');
                continue;
            }
            Item::Node(d, depth, chain) => (d, depth, chain),
        };
        indent(out, depth);
        let fact = rename(&d.fact.text, f, line_of);
        let (text, premises) = match &d.reason {
            Reason::Input => {
                let _ = writeln!(out, "{fact}  [fact]");
                continue;
            }
            Reason::Fact { .. } => {
                let _ = writeln!(out, "{fact}  [spec fact]");
                continue;
            }
            Reason::Rule { text, premises, .. } => (text, premises),
        };
        let _ = writeln!(out, "{fact}  by  {text}");
        let chain = match chain {
            Chain::Start => measure(d),
            c => c,
        };
        let next = chain_child(d);
        for p in premises.iter().rev() {
            let item = match p {
                Premise::Derived(c) if next.is_some_and(|n| std::ptr::eq(n, c)) => match chain {
                    Chain::Fold {
                        left: 0,
                        skipped,
                        tail,
                    } => {
                        stack.push(Item::Node(tail, depth + 2, Chain::Show));
                        Item::Line(
                            depth + 1,
                            format!("... {skipped} more {} steps ...", chain_relations(c, tail)),
                        )
                    }
                    Chain::Fold {
                        left,
                        skipped,
                        tail,
                    } => Item::Node(
                        c,
                        depth + 1,
                        Chain::Fold {
                            left: left - 1,
                            skipped,
                            tail,
                        },
                    ),
                    Chain::Start | Chain::Show => Item::Node(c, depth + 1, Chain::Show),
                },
                Premise::Derived(c) => Item::Node(c, depth + 1, Chain::Start),
                Premise::Absent { text, .. } => Item::Line(
                    depth + 1,
                    format!("not {}  [absent]", rename(text, f, line_of)),
                ),
                Premise::Holds { text, .. } => {
                    Item::Line(depth + 1, format!("{}  [holds]", rename(text, f, line_of)))
                }
            };
            stack.push(item);
        }
    }
}

/// The violation relations of the spec, in report order.
pub const VIOLATION_RELATIONS: [&str; 24] = [
    "error",
    "use_after_move",
    "use_before_set",
    "moved_immovable",
    "unconsumed",
    "overwritten",
    "abort_unhandled",
    "live_across_multi",
    "unauthorized_mut",
    "unauthorized_effect",
    "shared_mutation",
    "alias_conflict",
    "task_conflict",
    "nonportable_capture",
    "shared_mut_capture",
    "root_handler_in_lib",
    "arg_outside",
    "ref_outside",
    "not_uniq",
    "arg_effect_outside",
    "flow_effect_outside",
    "sim_in_lib",
    "unhandled_effect",
    "embedded_effect",
];

/// Returns the key of a fact of the specification in its body.
///
/// The key is the fact in Datalog syntax, for example `error(v1, n6)`. A
/// diagnostic holds the keys of the facts that it reports
/// (`Diagnostic::facts`), and [`Explained::key`] is the key of the explained
/// fact. Two bodies can have the same name and the same ids, so
/// [`body_key`] adds the body to the key. An argument whose text is a number
/// is an integer, such as the index of a parameter; each other argument is a
/// symbol.
pub fn fact_key(relation: &str, args: &[&dyn std::fmt::Display]) -> String {
    let args: Vec<String> = args
        .iter()
        .map(|a| {
            let text = a.to_string();
            match text.parse::<i64>() {
                Ok(i) => weft_datalog::Const::Int(i).to_string(),
                Err(_) => weft_datalog::Const::Sym(text).to_string(),
            }
        })
        .collect();
    format!("{relation}({})", args.join(", "))
}

/// The key ([`fact_key`]) of each violation of `v`, with its relation, in
/// the order of [`VIOLATION_RELATIONS`]. `stealable` is not a violation.
///
/// The pattern names each field of [`Violations`] with no `..`, so a new
/// field does not compile until it is here. The driver gives the keys to
/// the verified cover (`weft_verified::verdict::uncovered`).
pub fn violation_keys(v: &Violations) -> Vec<(&'static str, String)> {
    let Violations {
        error,
        use_after_move,
        use_before_set,
        moved_immovable,
        unconsumed,
        overwritten,
        abort_unhandled,
        live_across_multi,
        unauthorized_mut,
        unauthorized_effect,
        shared_mutation,
        alias_conflict,
        task_conflict,
        nonportable_capture,
        shared_mut_capture,
        root_handler_in_lib,
        arg_outside,
        ref_outside,
        not_uniq,
        arg_effect_outside,
        flow_effect_outside,
        sim_in_lib,
        unhandled_effect,
        embedded_effect,
        stealable: _,
    } = v;
    let mut out = Vec::new();
    let mut add = |rel: &'static str, args: &[&dyn std::fmt::Display]| {
        out.push((rel, fact_key(rel, args)));
    };
    for (rel, set) in [
        ("error", error),
        ("use_after_move", use_after_move),
        ("use_before_set", use_before_set),
        ("moved_immovable", moved_immovable),
        ("unconsumed", unconsumed),
        ("overwritten", overwritten),
        ("abort_unhandled", abort_unhandled),
        ("live_across_multi", live_across_multi),
    ] {
        for (a, b) in set {
            add(rel, &[a, b]);
        }
    }
    for (a, b) in unauthorized_mut {
        add("unauthorized_mut", &[a, b]);
    }
    for (a, b) in unauthorized_effect {
        add("unauthorized_effect", &[a, b]);
    }
    for (a, b) in shared_mutation {
        add("shared_mutation", &[a, b]);
    }
    for (a, b, c) in alias_conflict {
        add("alias_conflict", &[a, b, c]);
    }
    for (a, b) in task_conflict {
        add("task_conflict", &[a, b]);
    }
    for (rel, set) in [
        ("nonportable_capture", nonportable_capture),
        ("shared_mut_capture", shared_mut_capture),
    ] {
        for (a, b) in set {
            add(rel, &[a, b]);
        }
    }
    for a in root_handler_in_lib {
        add("root_handler_in_lib", &[a]);
    }
    for (a, b, c) in arg_outside {
        add("arg_outside", &[a, b, c]);
    }
    for (a, b) in ref_outside {
        add("ref_outside", &[a, b]);
    }
    for (a, b) in not_uniq {
        add("not_uniq", &[a, b]);
    }
    for (rel, set) in [
        ("arg_effect_outside", arg_effect_outside),
        ("flow_effect_outside", flow_effect_outside),
    ] {
        for (a, b, c) in set {
            add(rel, &[a, b, c]);
        }
    }
    for a in sim_in_lib {
        add("sim_in_lib", &[a]);
    }
    for (rel, set) in [
        ("unhandled_effect", unhandled_effect),
        ("embedded_effect", embedded_effect),
    ] {
        for (a, b) in set {
            add(rel, &[a, b]);
        }
    }
    out
}

/// Returns the key of fact `key` ([`fact_key`]) of body `body`, the index of
/// the body in `Analysis::bodies`, for example `body 3: error(v1, n6)`.
///
/// Two bodies can have the same name: functions in two modules, or two
/// tests. Sema gives equal bodies equal ids too. The index of the body makes
/// the key unique in a program, so `weft check --explain` links each
/// derivation to the diagnostic of its own body.
pub fn body_key(body: usize, key: &str) -> String {
    format!("body {body}: {key}")
}

/// One explained violation: the fact and its derivation tree.
#[derive(Clone, Debug)]
pub struct Explained {
    /// The key of the fact in its body ([`fact_key`]). The diagnostic that
    /// reports the fact has it, with the body ([`body_key`]), in
    /// `Diagnostic::facts`.
    pub key: String,
    /// The violation relation.
    pub relation: String,
    /// The derived fact, with source names.
    pub fact: String,
    /// The derivation tree, with source names.
    pub tree: String,
    /// The derivation as JSON, with raw ids.
    pub json: String,
}

/// Runs the spec with provenance and explains every violation of one function.
pub fn explain(
    f: &FnFacts,
    line_of: &dyn Fn(u32) -> usize,
) -> Result<Vec<Explained>, weft_datalog::Error> {
    let out = evaluate_spec(f, true)?;
    let mut v = Vec::new();
    for rel in VIOLATION_RELATIONS {
        for t in out.tuples(rel) {
            if let Some(d) = out.explain(rel, &t) {
                v.push(Explained {
                    key: out.display_tuple(rel, &t),
                    relation: rel.to_string(),
                    fact: rename(&out.display_tuple(rel, &t), f, line_of),
                    tree: render_derivation(&d, f, line_of),
                    json: d.to_json(out.interner()),
                });
            }
        }
    }
    Ok(v)
}
