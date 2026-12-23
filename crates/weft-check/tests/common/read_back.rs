//! Reads the Datalog text of the input facts (`bridge::facts_text`) back into
//! typed relations, and compares them with the tables that the verified checks
//! read (`FnFacts::tables`, `FnFacts::eff_tables`). Trusted-base item T4
//! (`docs/plan/trusted-base.md`).
//!
//! The comparison does not use `bridge::each_fact`. It parses the text with
//! the Datalog parser, reads each id from its prefix (`n3`, `v0`, `p2`), and
//! compares each relation with the field of the tables of the same name. Each
//! relation in the text must be a relation that this module reads, so a fact
//! with a wrong name is a difference too.

use std::collections::{BTreeMap, BTreeSet};

use weft_check::bridge::facts_text;
use weft_datalog::{parse_program, Const};
use weft_facts::{
    is_one_step, is_wild_step, CapId, FnFacts, HandlerId, NodeId, PlaceId, RootKind, TaskId,
    TaskKind, VarId,
};
use weft_verified::input_facts::step_pairs;

/// A value of a fact that this module can read back.
trait Read: Sized + Ord + Clone + std::fmt::Debug {
    /// Reads the value, or `None` if it is not a value of this type.
    fn read(c: &Const) -> Option<Self>;
}

/// Reads an id with the prefix `prefix`, such as `n3`.
fn id(c: &Const, prefix: char) -> Option<u32> {
    match c {
        Const::Sym(s) => s.strip_prefix(prefix)?.parse().ok(),
        Const::Int(_) => None,
    }
}

macro_rules! read_id {
    ($($t:ident $p:literal),*) => {$(
        impl Read for $t {
            fn read(c: &Const) -> Option<Self> {
                id(c, $p).map($t)
            }
        }
    )*};
}
read_id!(NodeId 'n', VarId 'v', PlaceId 'p', CapId 'c', TaskId 't', HandlerId 'h');

impl Read for u32 {
    fn read(c: &Const) -> Option<Self> {
        match c {
            Const::Int(i) => Self::try_from(*i).ok(),
            Const::Sym(_) => None,
        }
    }
}

impl Read for String {
    fn read(c: &Const) -> Option<Self> {
        match c {
            Const::Sym(s) => Some(s.clone()),
            Const::Int(_) => None,
        }
    }
}

/// The facts of the text, by relation.
struct Text {
    facts: BTreeMap<String, Vec<Vec<Const>>>,
    /// The relations that the comparison read.
    read: BTreeSet<String>,
    /// The differences.
    diffs: Vec<String>,
}

impl Text {
    fn parse(src: &str) -> Result<Self, String> {
        let p = parse_program(src).map_err(|e| format!("the text does not parse: {e}"))?;
        if !p.rules().is_empty() {
            return Err("the text has a rule".into());
        }
        let mut facts: BTreeMap<String, Vec<Vec<Const>>> = BTreeMap::new();
        for f in p.facts() {
            facts
                .entry(f.relation.clone())
                .or_default()
                .push(f.values.clone());
        }
        Ok(Self {
            facts,
            read: BTreeSet::new(),
            diffs: Vec::new(),
        })
    }

    /// The tuples of `rel`, each read with `one`.
    fn tuples<T: Ord + std::fmt::Debug>(
        &mut self,
        rel: &str,
        arity: usize,
        one: impl Fn(&[Const]) -> Option<T>,
    ) -> Vec<T> {
        self.read.insert(rel.to_string());
        let mut out = Vec::new();
        for vals in self.facts.get(rel).map_or(&[][..], Vec::as_slice) {
            match (vals.len() == arity).then(|| one(vals)).flatten() {
                Some(t) => out.push(t),
                None => self
                    .diffs
                    .push(format!("{rel}: a fact with bad values {vals:?}")),
            }
        }
        out.sort();
        out
    }

    /// Compares the tuples of `rel` with `want`, as sorted lists.
    fn same<T: Ord + std::fmt::Debug>(&mut self, rel: &str, got: &[T], mut want: Vec<T>) {
        want.sort();
        if got != want.as_slice() {
            self.diffs.push(format!(
                "{rel}: the text has {got:?}, the tables have {want:?}"
            ));
        }
    }

    fn rel0(&mut self, rel: &str, want: bool) {
        let got = self.tuples(rel, 0, |_| Some(()));
        self.same(rel, &got, if want { vec![()] } else { vec![] });
    }

    fn rel1<A: Read>(&mut self, rel: &str, want: Vec<A>) {
        let got = self.tuples(rel, 1, |v| A::read(&v[0]));
        self.same(rel, &got, want);
    }

    fn rel2<A: Read, B: Read>(&mut self, rel: &str, want: Vec<(A, B)>) {
        let got = self.tuples(rel, 2, |v| Some((A::read(&v[0])?, B::read(&v[1])?)));
        self.same(rel, &got, want);
    }

    fn rel3<A: Read, B: Read, C: Read>(&mut self, rel: &str, want: Vec<(A, B, C)>) {
        let got = self.tuples(rel, 3, |v| {
            Some((A::read(&v[0])?, B::read(&v[1])?, C::read(&v[2])?))
        });
        self.same(rel, &got, want);
    }
}

/// The ids `0..n` with the property `f`.
fn ids<T>(n: usize, mk: fn(u32) -> T, f: impl Fn(usize) -> bool) -> Vec<T> {
    (0..n)
        .filter(|&i| f(i))
        .map(|i| mk(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect()
}

/// Reads the text of the facts of `f` back and compares each relation with
/// the tables of `f`. Returns the differences.
pub fn differences(f: &FnFacts) -> Vec<String> {
    let mut x = match Text::parse(&facts_text(f)) {
        Ok(x) => x,
        Err(e) => return vec![e],
    };
    let t = f.tables();
    let e = f.eff_tables();
    let np = t.places.len();
    let last = |i: usize| t.places[i].steps.last();
    x.rel1("place", ids(np, PlaceId, |_| true));
    x.rel2(
        "parent",
        (0..np)
            .filter_map(|i| Some((PlaceId(u32::try_from(i).ok()?), t.places[i].parent?)))
            .collect(),
    );
    x.rel1(
        "unstable",
        ids(np, PlaceId, |i| last(i).is_some_and(|s| s.unstable)),
    );
    x.rel1(
        "wildcard",
        ids(np, PlaceId, |i| last(i).is_some_and(is_wild_step)),
    );
    x.rel1(
        "one_place",
        ids(np, PlaceId, |i| last(i).is_some_and(is_one_step)),
    );
    x.rel1(
        "param_rooted",
        ids(np, PlaceId, |i| {
            matches!(
                t.root_kinds.get(t.places[i].root.index()),
                Some(RootKind::Param | RootKind::Group)
            )
        }),
    );
    let pairs = step_pairs(&t);
    let pair = |i: usize| PlaceId(u32::try_from(i).unwrap_or(u32::MAX));
    let alias = pairs
        .iter()
        .filter(|p| p.alias)
        .map(|p| (pair(p.a), pair(p.b)));
    x.rel2("step_alias", alias.collect());
    let within = pairs
        .iter()
        .filter(|p| p.within)
        .map(|p| (pair(p.a), pair(p.b)));
    x.rel2("step_within", within.collect());

    let nv = t.vars.len();
    x.rel1("linear", ids(nv, VarId, |i| t.vars[i].linear));
    x.rel1("has_on_abort", ids(nv, VarId, |i| t.vars[i].has_on_abort));
    x.rel1("once_var", ids(nv, VarId, |i| t.vars[i].once));
    x.rel1("immovable", ids(nv, VarId, |i| t.vars[i].immovable));
    x.rel1("nonportable", ids(nv, VarId, |i| t.vars[i].nonportable));
    x.rel1("uniq", ids(nv, VarId, |i| t.vars[i].uniq));

    let nt = t.task_kinds.len();
    x.rel1("task", ids(nt, TaskId, |_| true));
    x.rel1(
        "fork_task",
        ids(nt, TaskId, |i| t.task_kinds[i] == TaskKind::Fork),
    );

    macro_rules! rels {
        ($m:ident, $src:ident: $($name:ident),*) => {$(
            x.$m(stringify!($name), $src.$name.to_vec());
        )*};
    }
    rels!(rel2, t: cfg_edge, points_into, mutates_at, reads_at, performs_at, performs_once_at,
        footprint,
        rebound_at, uses, moved_at, scope_end, overwrites, unset_at, empty_at, unwound_at,
        owner, moved_part, rest_linear, renews_at, releases_at, spared_at, spawned_at, joined_at,
        task_reads, task_writes, captures, mut_through, kept, spawns_in, lends_mut,
        writes_via, resumes_at, ref_at, ref_in, uniq_param, arg_aliased);
    rels!(rel1, t: may_abort, multi_at, clause_multi, body_multi, declared_mut, shared_root,
        opaque);
    rels!(rel3, t: call_mut, call_arg, arg_at, param_in);
    rels!(rel2, e: escapes_at, clause_performs);
    rels!(rel1, e: declared_effect, sim_run_at);
    rels!(rel3, e: fn_arg_effect, param_effect, fn_flow_effect, flow_effect);
    x.rel1("std_effect", e.std_effects.to_vec());
    x.rel0("has_signature", e.has_signature);
    x.rel0("library", e.library);
    x.rel0("started", e.started);
    x.rel0("no_runtime", e.no_runtime);
    let nh = e.handlers.len();
    x.rel2(
        "handler",
        (0..nh)
            .map(|i| {
                let h = HandlerId(u32::try_from(i).unwrap_or(u32::MAX));
                (h, String::from(e.handlers[i].effect.as_str()))
            })
            .collect(),
    );
    x.rel1("sim_root", ids(nh, HandlerId, |i| e.handlers[i].sim_root));

    let unread: Vec<_> = x
        .facts
        .keys()
        .filter(|r| !x.read.contains(*r))
        .cloned()
        .collect();
    for r in unread {
        x.diffs.push(format!(
            "{r}: the text has a relation that the tables do not have"
        ));
    }
    x.diffs
}
