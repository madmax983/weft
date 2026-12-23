//! Gate 1b, part 1: the production checker and the Datalog spec agree on random facts.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use proptest::prelude::*;

#[path = "common/read_back.rs"]
mod read_back;
use weft_check::{bridge, check, check_counted, evidence, Cause};
use weft_facts::{
    CapId, FnFacts, HandlerId, HandlerInfo, NodeId, PlaceId, RootKind, Span, Step, StepKind,
    TaskId, TaskKind, VarId, VarInfo, VarKind,
};

#[derive(Clone, Debug)]
struct Shape {
    nodes: usize,
    edges: Vec<(usize, usize)>,
    roots: Vec<u8>,
    places: Vec<(usize, u8, u8, bool)>,
    vars: Vec<[bool; 6]>,
    rels: Vec<(u8, usize, usize, usize)>,
    tasks: Vec<bool>,
    handlers: Vec<(bool, u8)>,
    flags: (bool, bool, bool, bool),
    std: (bool, bool),
}

fn step(kind: u8, id: u8, unstable: bool) -> Step {
    // Wildcard places, and one-place wildcard places of two instances.
    match kind % 9 {
        7 => return weft_facts::WILD,
        8 => return weft_facts::wild_one(u32::from(id % 2)),
        _ => {}
    }
    let id = u32::from(id % 3);
    let kind = match kind % 6 {
        0 => StepKind::Field { id },
        1 => StepKind::Variant { id },
        2 => StepKind::Elem,
        3 => StepKind::Seg {
            split: id % 2,
            hi: false,
        },
        4 => StepKind::Seg {
            split: id % 2,
            hi: true,
        },
        _ => StepKind::Deref,
    };
    Step { kind, unstable }
}

fn build(s: &Shape) -> FnFacts {
    let mut f = FnFacts {
        name: "random".into(),
        ..FnFacts::default()
    };
    for (i, k) in s.roots.iter().enumerate() {
        let kind = match k % 4 {
            0 => RootKind::Param,
            1 => RootKind::Local,
            2 => RootKind::Group,
            _ => RootKind::Arg,
        };
        f.add_root(format!("r{i}"), kind);
    }
    for &(parent, kind, id, unstable) in &s.places {
        let p = PlaceId(u32::try_from(parent % f.places.len()).unwrap());
        if f.place(p).steps.len() < 4 {
            f.child(p, step(kind, id, unstable), &format!(".s{kind}{id}"));
        }
    }
    for (i, flags) in s.vars.iter().enumerate() {
        let mut v = VarInfo::plain(format!("x{i}"), VarKind::Local, Span::default(), "T");
        v.flags.linear = flags[0];
        v.flags.has_on_abort = flags[1];
        v.flags.once = flags[2];
        v.flags.immovable = flags[3];
        v.flags.nonportable = flags[4];
        v.flags.uniq = flags[5];
        f.add_var(v);
    }
    for _ in 0..s.nodes {
        f.add_node(Span::default(), "n", "");
    }
    for (i, &fork) in s.tasks.iter().enumerate() {
        let _ = i;
        f.add_task(
            if fork {
                TaskKind::Fork
            } else {
                TaskKind::Spawn
            },
            Span::default(),
        );
    }
    for &(sim_root, e) in &s.handlers {
        f.handlers.push(HandlerInfo {
            rec: weft_facts::THandler {
                effect: format!("E{}", e % 2),
                sim_root,
            },
            span: Span::default(),
        });
    }
    // `std_effect(E)` for some of the effect names.
    for (i, std) in [s.std.0, s.std.1].into_iter().enumerate() {
        if std {
            f.std_effects.push(format!("E{i}"));
        }
    }
    let caps = 2u32;
    f.caps = caps;
    let n = |x: usize| NodeId(u32::try_from(x % s.nodes).unwrap());
    let np = f.places.len();
    let p = |x: usize| PlaceId(u32::try_from(x % np).unwrap());
    let nv = s.vars.len();
    let v = |x: usize| VarId(u32::try_from(x % nv).unwrap());
    let nt = s.tasks.len().max(1);
    let t = |x: usize| TaskId(u32::try_from(x % nt).unwrap());
    for &(a, b) in &s.edges {
        f.cfg_edge.push((n(a), n(b)));
    }
    let has_tasks = !s.tasks.is_empty();
    let nh = s.handlers.len();
    let cap = |x: usize| CapId(u32::try_from(x).unwrap() % caps);
    for &(rel, a, b, c) in &s.rels {
        let idx = u32::try_from(c % 3).unwrap();
        match rel % 50 {
            0 => f.points_into.push((v(a), p(b))),
            1 => f.mutates_at.push((n(a), p(b))),
            2 => f.reads_at.push((n(a), p(b))),
            3 => {
                let x = (n(a), CapId(u32::try_from(b).unwrap() % caps));
                f.performs_at.push(x);
                // A perform of a `once` operation: no `multi` point.
                if c % 3 == 1 {
                    f.performs_once_at.push(x);
                }
            }
            4 => f
                .footprint
                .push((CapId(u32::try_from(a).unwrap() % caps), p(b))),
            5 => f.rebound_at.push((v(a), n(b))),
            6 => f.uses.push((v(a), n(b))),
            7 => {
                f.moved_at.push((v(a), n(b)));
                f.uses.push((v(a), n(b)));
                // A move of a part can leave a linear part.
                if c % 3 == 0 {
                    f.rest_linear.push((v(a), n(b)));
                }
                // A clause run that moves the value and then gives it a new
                // value (ADR 0026), also with no overwrite.
                if c % 4 == 1 {
                    f.renews_at.push((v(a), n(b)));
                    if c % 8 == 1 {
                        f.overwrites.push((v(a), n(b)));
                    }
                }
            }
            8 => f.scope_end.push((v(a), n(b))),
            9 => f.may_abort.push(n(a)),
            10 => f.multi_at.push(n(a)),
            11 => f.declared_mut.push(p(a)),
            // More `escapes_at` facts for W0805 and W0803.
            12 | 46 => f.escapes_at.push((n(a), format!("E{}", b % 2))),
            13 => f.declared_effect.push(format!("E{}", a % 2)),
            14 => f.shared_root.push(p(a)),
            15 if has_tasks => f.spawned_at.push((t(a), n(b))),
            16 if has_tasks => f.joined_at.push((t(a), n(b))),
            17 if has_tasks => f.task_reads.push((t(a), p(b))),
            18 if has_tasks => f.task_writes.push((t(a), p(b))),
            19 if has_tasks => {
                f.captures.push((t(a), v(b)));
                if c % 2 == 0 {
                    f.mut_through.push((t(a), v(b)));
                }
            }
            20 => f.call_mut.push((n(a), p(b), u32::try_from(c % 3).unwrap())),
            21 => f.call_arg.push((n(a), p(b), u32::try_from(c % 3).unwrap())),
            22 => f.owner.push((p(a), v(b))),
            23 => f.moved_part.push((p(a), n(b))),
            24 => f.lends_mut.push((n(a), p(b))),
            25 => f.clause_multi.push(cap(a)),
            26 => f.body_multi.push(cap(a)),
            27 => f.resumes_at.push((n(a), cap(b))),
            28 if nh > 0 => f.clause_performs.push((
                HandlerId(u32::try_from(a % nh).unwrap()),
                format!("E{}", b % 2),
            )),
            29 => f.overwrites.push((v(a), n(b))),
            30 => f.unset_at.push((v(a), n(b))),
            31 => f.empty_at.push((v(a), n(b))),
            32 => f.unwound_at.push((v(a), n(b))),
            33 => f.releases_at.push((n(a), p(b))),
            34 => f.writes_via.push((n(a), v(b))),
            35 => f.spared_at.push((v(a), n(b))),
            36 if has_tasks => f.kept.push((t(a), p(b))),
            37 if has_tasks => f.spawns_in.push((t(a), t(b))),
            38 if has_tasks => f.opaque.push(t(a)),
            39 => f.arg_at.push((n(a), idx, p(b))),
            40 => f.param_in.push((n(a), idx, p(b))),
            41 => f.uniq_param.push((n(a), idx)),
            42 => f.arg_aliased.push((n(a), idx)),
            // W0705: the arguments (`arg_effect_outside`) and the receiving
            // positions (`flow_effect_outside`, ADR 0014).
            43 if (c / 3) % 2 == 0 => f.fn_arg_effect.push((n(a), idx, format!("E{}", b % 2))),
            43 => f.fn_flow_effect.push((n(a), idx, format!("E{}", b % 2))),
            44 if (c / 3) % 2 == 0 => f.param_effect.push((n(a), idx, format!("E{}", b % 2))),
            44 => f.flow_effect.push((n(a), idx, format!("E{}", b % 2))),
            45 => f.sim_run_at.push(n(a)),
            47 => f.ref_at.push((n(a), p(b))),
            48 => f.ref_in.push((n(a), p(b))),
            49 => f.rest_linear.push((v(a), n(b))),
            _ => {}
        }
    }
    f.has_signature = s.flags.0;
    f.library = s.flags.1;
    f.started = s.flags.2;
    f.no_runtime = s.flags.3;
    f.normalize();
    f
}

fn shape() -> impl Strategy<Value = Shape> {
    (
        1usize..10,
        prop::collection::vec((0usize..10, 0usize..10), 0..18),
        prop::collection::vec(any::<u8>(), 1..4),
        prop::collection::vec((0usize..20, any::<u8>(), any::<u8>(), any::<bool>()), 0..10),
        prop::collection::vec(any::<[bool; 6]>(), 1..5),
        prop::collection::vec((any::<u8>(), 0usize..20, 0usize..20, 0usize..6), 0..40),
        prop::collection::vec(any::<bool>(), 0..3),
        prop::collection::vec((any::<bool>(), any::<u8>()), 0..3),
        (any::<bool>(), any::<bool>(), any::<bool>(), any::<bool>()),
        (any::<bool>(), any::<bool>()),
    )
        .prop_map(
            |(nodes, edges, roots, places, vars, rels, tasks, handlers, flags, std)| Shape {
                nodes,
                edges,
                roots,
                places,
                vars,
                rels,
                tasks,
                handlers,
                flags,
                std,
            },
        )
}

/// The relations of W0301, W0302 and W0304, for [`shared_shape`].
const SHARED_RELS: [u8; 24] = [
    0, 0, 0, 0, 0, 0, 1, 1, 1, 5, 6, 6, 6, 6, 6, 6, 7, 8, 22, 23, 24, 32, 33, 34,
];

/// Facts with many references into few places: the references share their
/// witnesses and their gen nodes, so the checker shares a search of the whole
/// graph between them (`rules::invalidation`).
fn shared_shape() -> impl Strategy<Value = Shape> {
    (
        2usize..8,
        prop::collection::vec((0usize..8, 0usize..8), 0..16),
        prop::collection::vec((0usize..2, any::<u8>(), any::<u8>(), any::<bool>()), 0..3),
        prop::collection::vec(any::<[bool; 6]>(), 4..12),
        prop::collection::vec((0usize..SHARED_RELS.len(), 0usize..24, 0usize..24), 20..80),
    )
        .prop_map(|(nodes, edges, places, vars, rels)| Shape {
            nodes,
            edges,
            roots: vec![1],
            places,
            vars,
            rels: rels
                .into_iter()
                .map(|(k, a, b)| (SHARED_RELS[k], a, b, 0))
                .collect(),
            tasks: Vec::new(),
            handlers: Vec::new(),
            flags: (false, false, false, false),
            std: (false, false),
        })
}

/// Facts with more than `REGION_MIN` (32) nodes that change one root: each
/// reference has many candidate witnesses, so the checker looks for them in
/// the region of the reference only (`Ctx::region`, `rules::invalidation`).
fn region_shape() -> impl Strategy<Value = Shape> {
    (
        40usize..100,
        prop::collection::vec((0usize..100, 0usize..100), 30..160),
        prop::collection::vec((0usize..2, any::<u8>(), any::<u8>(), any::<bool>()), 0..3),
        prop::collection::vec(any::<[bool; 6]>(), 4..16),
        prop::collection::vec(
            (0usize..SHARED_RELS.len(), 0usize..100, 0usize..100),
            100..300,
        ),
    )
        .prop_map(|(nodes, edges, places, vars, rels)| Shape {
            nodes,
            edges,
            roots: vec![1],
            places,
            vars,
            rels: rels
                .into_iter()
                .map(|(k, a, b)| (SHARED_RELS[k], a, b, 0))
                .collect(),
            tasks: Vec::new(),
            handlers: Vec::new(),
            flags: (false, false, false, false),
            std: (false, false),
        })
}

/// The checker and the spec give the same violations.
fn agrees(f: &FnFacts) -> Result<(), TestCaseError> {
    let fast = check(f).violations;
    let spec = bridge::check_spec(f).expect("spec evaluates");
    prop_assert_eq!(fast, spec);
    Ok(())
}

/// The checker and the spec give the violations of `f` on `f` with the rows
/// that no rule reads removed. The prune can give the places new ids: a
/// place of the pruned facts maps back to the place of `f` with its root and
/// its steps.
fn pruned_agrees(f: &FnFacts) -> Result<(), TestCaseError> {
    let whole = check(f).violations;
    let mut g = f.clone();
    weft_sema::factgen::prune::prune(&mut g);
    let back = |q: PlaceId| -> PlaceId {
        let info = g.place(q);
        let i = f
            .places
            .iter()
            .position(|x| x.root == info.root && x.steps == info.steps)
            .expect("each place of the pruned facts is a place of the facts");
        PlaceId(u32::try_from(i).unwrap())
    };
    let old_ids = |mut v: weft_facts::Violations| {
        v.unauthorized_mut = v
            .unauthorized_mut
            .into_iter()
            .map(|(n, q)| (n, back(q)))
            .collect();
        v.shared_mutation = v
            .shared_mutation
            .into_iter()
            .map(|(n, q)| (n, back(q)))
            .collect();
        v.alias_conflict = v
            .alias_conflict
            .into_iter()
            .map(|(n, a, b)| (n, back(a), back(b)))
            .collect();
        v.arg_outside = v
            .arg_outside
            .into_iter()
            .map(|(n, i, q)| (n, i, back(q)))
            .collect();
        v.ref_outside = v
            .ref_outside
            .into_iter()
            .map(|(n, q)| (n, back(q)))
            .collect();
        v
    };
    prop_assert_eq!(&old_ids(check(&g).violations), &whole);
    let spec = bridge::check_spec(&g).expect("spec evaluates");
    prop_assert_eq!(old_ids(spec), whole);
    Ok(())
}

/// Nodes that lead to one node and give nested sets of variables new values:
/// the abort shape of stage C1.4b (`prune::share_new_values`).
#[derive(Clone, Debug)]
struct Fan {
    /// The node that the nodes of the fan lead to.
    to: usize,
    /// For each node of the fan: its predecessor, the size of its set (the
    /// first variables of `order`), and another row at the node.
    arms: Vec<(usize, usize, u8, usize)>,
    /// The order of the variables in the sets.
    order: Vec<usize>,
}

fn fan() -> impl Strategy<Value = Fan> {
    (
        0usize..10,
        prop::collection::vec((0usize..10, 0usize..8, any::<u8>(), 0usize..8), 2..7),
        prop::collection::vec(0usize..8, 1..8),
    )
        .prop_map(|(to, arms, order)| Fan { to, arms, order })
}

/// Adds the nodes of the fan `fan` to the facts `f`. Some nodes of the fan
/// have a row of another relation too: `uses`, `reads_at`, or a row that
/// keeps the node out of a chain (`may_abort`, `multi_at`, `resumes_at`,
/// `moved_at`, `unset_at`, `scope_end`, `mutates_at`, `spawned_at`).
fn with_fan(mut f: FnFacts, fan: &Fan) -> FnFacts {
    let base = f.nodes.len();
    let nv = f.vars.len();
    let np = f.places.len();
    let node = |x: usize| NodeId(u32::try_from(x % base).unwrap());
    let var = |x: usize| VarId(u32::try_from(x % nv).unwrap());
    for &(pred, size, other, a) in &fan.arms {
        let x = f.add_node(Span::default(), "n", "");
        f.cfg_edge.push((node(pred), x));
        f.cfg_edge.push((x, node(fan.to)));
        for &v in fan.order.iter().take(size) {
            f.rebound_at.push((var(v), x));
        }
        let place = PlaceId(u32::try_from(a % np).unwrap());
        match other % 16 {
            0 | 1 => f.uses.push((var(a), x)),
            2 => f.reads_at.push((x, place)),
            3 => f.may_abort.push(x),
            4 => f.multi_at.push(x),
            5 => f.resumes_at.push((x, CapId(0))),
            6 => f.moved_at.push((var(a), x)),
            7 => f.unset_at.push((var(a), x)),
            8 => f.scope_end.push((var(a), x)),
            9 => f.mutates_at.push((x, place)),
            10 if !f.tasks.is_empty() => f.spawned_at.push((TaskId(0), x)),
            _ => {}
        }
    }
    f.normalize();
    f
}

/// The evidence of W0301 and W0405 is a derivation of the spec, and each
/// violation has one piece of it (`weft_check::evidence`).
fn evidence_agrees(f: &FnFacts) -> Result<(), TestCaseError> {
    let r = check(f);
    let out = evidence::evaluate_probes(f).expect("spec evaluates");
    prop_assert_eq!(evidence::differences(f, &r, &out), Vec::<String>::new());
    Ok(())
}

/// Each use of a reference that a node of the spec invalidates has one piece
/// of evidence: the first node that invalidates the reference and reaches the
/// use alone. The test finds that node from the spec alone. It takes all the
/// nodes of `invalidated_at(R, P)` of the spec for the reference, in order,
/// and the first one whose propagation reaches the use. So it checks all gen
/// nodes, not only the nodes of the evidence, and a use with no such node has
/// no error and no evidence.
fn first_evidence(f: &FnFacts) -> Result<(), TestCaseError> {
    let r = check(f);
    let out = evidence::evaluate_probes(f).expect("spec evaluates");
    let id = |v, prefix: char| -> u32 {
        let text = out.display_value(v);
        let text = text.trim_matches('"');
        text.strip_prefix(prefix)
            .and_then(|x| x.parse().ok())
            .unwrap_or_else(|| panic!("bad id {text}"))
    };
    let mut gens: Vec<(VarId, NodeId)> = out
        .tuples("invalidated_at")
        .iter()
        .map(|t| (VarId(id(t[0], 'v')), NodeId(id(t[1], 'n'))))
        .collect();
    gens.sort();
    gens.dedup();
    let n = f.nodes.len();
    let mut succ = vec![Vec::new(); n];
    for &(a, b) in &f.cfg_edge {
        succ[a.index()].push(b.index());
    }
    let reaches = |v: VarId, at: NodeId, u: NodeId| {
        let mut kill = vec![false; n];
        for &(x, q) in &f.rebound_at {
            if x == v {
                kill[q.index()] = true;
            }
        }
        let mut one = vec![false; n];
        one[at.index()] = true;
        weft_verified::dataflow::propagate(&succ, &one, &kill)[u.index()]
    };
    for &(v, u) in &f.uses {
        let first = gens
            .iter()
            .filter(|&&(x, _)| x == v)
            .map(|&(_, p)| p)
            .find(|&p| reaches(v, p, u));
        let evidence: Vec<_> = r
            .invalidations
            .iter()
            .filter(|i| i.var == v && i.used_at == u)
            .collect();
        match first {
            None => {
                prop_assert!(evidence.is_empty(), "{:?}", evidence);
                prop_assert!(!r.violations.error.contains(&(v, u)));
            }
            Some(p) => {
                prop_assert_eq!(evidence.len(), 1, "use {:?}", (v, u));
                prop_assert_eq!(evidence[0].at, p, "{:?}", evidence[0]);
                prop_assert!(r.violations.error.contains(&(v, u)));
            }
        }
    }
    // Each piece of evidence is a witness of the spec at its node.
    let witness = r
        .invalidations
        .iter()
        .filter(|inv| match inv.cause {
            Cause::Mutation(m) => {
                f.mutates_at.contains(&(inv.at, m))
                    || f.performs_at
                        .iter()
                        .any(|&(q, c)| q == inv.at && f.footprint.contains(&(c, m)))
            }
            Cause::Lend(m) => f.lends_mut.contains(&(inv.at, m)),
            Cause::Move(o) => f.moved_at.contains(&(o, inv.at)),
            Cause::ScopeEnd(o) => f.scope_end.contains(&(o, inv.at)),
            Cause::Unwound(o) => f.unwound_at.contains(&(o, inv.at)),
            Cause::MovePart(m) => f.moved_part.contains(&(m, inv.at)),
            Cause::Release(m) => f.releases_at.contains(&(inv.at, m)),
        })
        .count();
    prop_assert_eq!(witness, r.invalidations.len());
    prop_assert_eq!(r.invalidations.len(), r.violations.error.len());
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: std::env::var("PROPTEST_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(512),
        ..ProptestConfig::default()
    })]

    #[test]
    fn checker_agrees_with_spec(s in shape()) {
        agrees(&build(&s))?;
    }

    /// The Datalog text of the random facts reads back into their tables
    /// (trusted-base item T4, `common/read_back.rs`).
    #[test]
    fn the_text_of_the_facts_reads_back_into_the_tables(s in shape()) {
        let d = read_back::differences(&build(&s));
        prop_assert!(d.is_empty(), "{}", d.join("\n"));
    }

    #[test]
    fn evidence_agrees_with_spec(s in shape()) {
        evidence_agrees(&build(&s))?;
    }

    #[test]
    fn each_invalid_use_has_the_first_evidence(s in shape()) {
        first_evidence(&build(&s))?;
    }

    /// The rows that the `ir` pipeline removes (`weft_sema::factgen::prune`,
    /// stage C1.4) change no violation: the checker and the spec give the
    /// violations of the whole facts on the pruned facts.
    #[test]
    fn pruned_facts_give_the_same_violations(s in shape()) {
        pruned_agrees(&build(&s))?;
    }

    /// The same for nodes that lead to one node and give nested sets of
    /// variables new values: the prune puts their rows on a chain of new
    /// nodes (stage C1.4b, `share_new_values`).
    #[test]
    fn shared_new_values_give_the_same_violations(s in shape(), fan in fan()) {
        pruned_agrees(&with_fan(build(&s), &fan))?;
    }

    /// The same, for references that share their witnesses.
    #[test]
    fn shared_witnesses_agree_with_spec(s in shared_shape()) {
        let f = build(&s);
        agrees(&f)?;
        evidence_agrees(&f)?;
        first_evidence(&f)?;
    }

    /// The same, for references with many candidate witnesses, which the
    /// checker looks for in the region of the reference only.
    #[test]
    fn region_witnesses_agree_with_spec(s in region_shape()) {
        let f = build(&s);
        let (_, work) = check_counted(&f);
        prop_assume!(work.region_nodes > 0);
        agrees(&f)?;
        evidence_agrees(&f)?;
        first_evidence(&f)?;
    }
}
