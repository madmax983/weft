//! The summary check (gap 3 of `docs/ir.md` 9.8, track P).
//!
//! A caller applies the summary of a callee as the most that the callee
//! changes. The proofs assume that the summary covers each change of the body
//! (`callee_effect` in `proofs/borrowing/src/model.rs`). This module makes
//! the mirror of the verified check `weft_verified::summary_check` from the
//! facts of a body and its published summary, and runs the check after the
//! fixpoint of the summaries (`super::callgraph::infer`).
//!
//! The rows of the body are the places of `mutates_at` and `lends_mut` of
//! the nodes of the body, and the `footprint` places of its `performs_at`,
//! whose root is a root of the interface: the pointee of a parameter
//! (`Param`), what the references behind a parameter point into (`Held`),
//! or an `rc` group. A change below a wildcard place is a change of its
//! base, as `super::summarize` says. A perform row is also covered when an
//! effect that the node gives to a caller (`escapes_at`) is in the row of
//! the summary. The steps of a row are the steps of the fact place, not the
//! steps of the summary: so the check does not repeat the projection of
//! `super::summarize`.

use std::collections::BTreeMap;

use weft_facts::{FnFacts, NodeId, PlaceId, Step, StepKind};
use weft_ir::BodyId;
use weft_verified::summary_check::{summary_gaps, BodyRow, SumMirror, SumPlace};

use super::summary::{IPlace, IRoot, IStep, Summary};
use crate::factgen::alpha::{Role, Roots};

/// The root code of a `Held` root (high 32 bits).
const HELD: u64 = 1 << 32;
/// The root code of an `rc` group root (high 32 bits).
const GROUP: u64 = 2 << 32;

/// The root code of the `rc` group of type definition `index`.
fn group_code(index: usize) -> u64 {
    GROUP | u64::try_from(index).map_or(0xFFFF_FFFF, |i| i & 0xFFFF_FFFF)
}

/// The rows of one body and the effects of the mirror, by text.
#[derive(Debug, Default)]
pub struct Rows {
    /// The rows.
    list: Vec<BodyRow>,
    /// The text of the place of each row, for a note.
    texts: Vec<String>,
    /// The identity of each effect name.
    effects: BTreeMap<String, u32>,
}

impl Rows {
    /// Adds row `r` with the text `text` of its place.
    fn push(&mut self, r: BodyRow, text: String) {
        self.list.push(r);
        self.texts.push(text);
    }

    /// The number of rows.
    pub fn len(&self) -> usize {
        self.list.len()
    }

    /// True if there is no row.
    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }
}

/// The identity of effect `e` in `ids`.
fn effect_id(ids: &mut BTreeMap<String, u32>, e: &str) -> u32 {
    let next = u32::try_from(ids.len()).unwrap_or(u32::MAX);
    *ids.entry(e.to_string()).or_insert(next)
}

/// The root code of the fact place `p` of body `entry`, if its root is a root
/// of the interface. A by-value parameter with no reference is not a root
/// of the interface here: the caller gives the value to the body, so a
/// change of it is a change of a local of the body, which the caller does
/// not see.
fn root_code(facts: &FnFacts, roots: &Roots, entry: BodyId, p: PlaceId) -> Option<u64> {
    let info = facts.places.get(p.index())?;
    match roots.role(info.root)? {
        Role::Param(b, i) if b == entry => Some(u64::from(i)),
        Role::Held(b, i) if b == entry => Some(HELD | u64::from(i)),
        Role::Group => {
            let a = roots.group_adt(info.root)?;
            Some(group_code(a.index()))
        }
        _ => None,
    }
}

/// The rows of body `entry` from its facts: its first `nodes` nodes.
///
/// `value_lends` are the `lends_mut` of the values of the parameters at the
/// nodes where the body runs them. They are no change of the body: a caller
/// applies the value that it gives at the call (part `runs`), with the
/// places that this value captures.
pub fn body_rows(
    facts: &FnFacts,
    roots: &Roots,
    entry: BodyId,
    nodes: usize,
    value_lends: &[(NodeId, PlaceId)],
) -> Rows {
    let mut out = Rows::default();
    let place = |m: PlaceId| -> Option<(SumPlace, String)> {
        let base = facts.wild_base(m).unwrap_or(m);
        let root = root_code(facts, roots, entry, base)?;
        let info = facts.places.get(base.index())?;
        Some((
            SumPlace {
                root,
                steps: info.steps.clone(),
            },
            info.display.clone(),
        ))
    };
    for (rel, list) in [
        ("mutates_at", &facts.mutates_at),
        ("lends_mut", &facts.lends_mut),
    ] {
        for &(n, m) in list {
            let lend = rel == "lends_mut";
            if n.index() >= nodes || (lend && value_lends.contains(&(n, m))) {
                continue;
            }
            if let Some((p, text)) = place(m) {
                out.push(
                    BodyRow {
                        place: p,
                        lend,
                        effect: None,
                    },
                    format!("{rel} {text}"),
                );
            }
        }
    }
    for &(n, cap) in &facts.performs_at {
        if n.index() >= nodes {
            continue;
        }
        let escaped: Vec<&String> = facts
            .escapes_at
            .iter()
            .filter(|(x, _)| *x == n)
            .map(|(_, e)| e)
            .collect();
        for &(c, m) in &facts.footprint {
            if c != cap {
                continue;
            }
            let Some((p, text)) = place(m) else { continue };
            // One row for each effect that the node gives to a caller: the
            // row is covered if one of them is in the row of the summary.
            let text = format!("performs_at {text}");
            if escaped.is_empty() {
                out.push(
                    BodyRow {
                        place: p,
                        lend: false,
                        effect: None,
                    },
                    text,
                );
            } else {
                for e in &escaped {
                    let id = effect_id(&mut out.effects, e);
                    let q = SumPlace {
                        root: p.root,
                        steps: p.steps.clone(),
                    };
                    out.push(
                        BodyRow {
                            place: q,
                            lend: false,
                            effect: Some(id),
                        },
                        text.clone(),
                    );
                }
            }
        }
    }
    out
}

/// The root code of interface root `r`, if a body row can have it.
fn iroot_code(r: &IRoot) -> Option<u64> {
    match r {
        IRoot::Param(i) => Some(u64::from(*i)),
        IRoot::Held(i) => Some(HELD | u64::from(*i)),
        IRoot::Group(a) => Some(group_code(a.index())),
        _ => None,
    }
}

/// The steps of a summary place in the mirror. A wildcard step ends the
/// steps: the place covers each place at or below its base. A side of a
/// split of a caller gets a split that no fact step names, so the place
/// covers nothing below it (the conservative choice).
fn isteps(steps: &[IStep]) -> Vec<Step> {
    let mut out = Vec::new();
    for s in steps {
        match s {
            IStep::Step(st, _) => out.push(*st),
            IStep::Wild => break,
            IStep::Seg { hi, unstable, .. } => out.push(Step {
                kind: StepKind::Seg {
                    split: u32::MAX,
                    hi: *hi,
                },
                unstable: *unstable,
            }),
        }
    }
    out
}

/// The mirror place of summary place `p` of summary `s`. A place of a
/// parameter with a stated `in` place starts at that place: the facts of
/// the body name the pointee of such a parameter by the place that it
/// states (`Summary::params`).
fn mirror_place(s: &Summary, p: &IPlace) -> Option<SumPlace> {
    if let IRoot::Param(i) = p.root {
        if let Some(ip) = s.params.get(i as usize).and_then(|pi| pi.in_place.as_ref()) {
            let mut steps = isteps(&ip.steps);
            if !ip.steps.iter().any(|x| matches!(x, IStep::Wild)) {
                steps.extend(isteps(&p.steps));
            }
            return Some(SumPlace {
                root: iroot_code(&ip.root)?,
                steps,
            });
        }
    }
    Some(SumPlace {
        root: iroot_code(&p.root)?,
        steps: isteps(&p.steps),
    })
}

/// The mirror of summary `s`, with the effect identities of `rows`. The
/// `muts` places are the part `muts`. The `lends` places are the part
/// `lends`, the places that the body gives to the runs of the values of its
/// interface (`Run::args`, `Run::held_by_arg`) and the part `frame_held`: a
/// caller applies them with the summary of the value that it gives
/// (`super::apply`). A run of a value that gets `Param(i)` also gets
/// `Held(i)`, the places that the references there point into.
fn mirror(s: &Summary, rows: &mut Rows) -> SumMirror {
    let muts = s
        .muts
        .iter()
        .filter_map(|(p, _)| mirror_place(s, p))
        .collect();
    let given: Vec<&IPlace> = s
        .lends
        .iter()
        .chain(s.runs.iter().flat_map(|r| r.args.iter()))
        .chain(
            s.runs
                .iter()
                .filter_map(|r| r.held_by_arg.as_ref())
                .flatten()
                .flatten(),
        )
        .chain(&s.frame_held)
        .collect();
    let mut lends: Vec<SumPlace> = given.iter().filter_map(|p| mirror_place(s, p)).collect();
    // A run gets the argument with the places that its references point
    // into: a lend of `Param(i)` also lends `Held(i)`.
    for p in &given {
        if let IRoot::Param(i) = p.root {
            lends.push(SumPlace {
                root: HELD | u64::from(i),
                steps: Vec::new(),
            });
        }
    }
    let mut effects = Vec::new();
    for p in &s.performs {
        if s.row_only.contains(&p.effect) {
            continue;
        }
        effects.push(effect_id(&mut rows.effects, &p.effect));
    }
    SumMirror {
        muts,
        lends,
        effects,
    }
}

/// Runs the verified check of the rows `rows` against summary `s`.
///
/// # Errors
///
/// Returns the text of the first place of the body that the summary does
/// not cover.
pub fn check(mut rows: Rows, s: &Summary) -> Result<(), String> {
    let m = mirror(s, &mut rows);
    match summary_gaps(&rows.list, &m) {
        None => Ok(()),
        Some(k) => Err(rows.texts.get(k).cloned().unwrap_or_default()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The field step `id`.
    fn field(id: u32) -> Step {
        Step {
            kind: StepKind::Field { id },
            unstable: false,
        }
    }

    /// A body that changes `p0.f1` (a mutable row) and lends `p1`.
    fn rows() -> Rows {
        let mut r = Rows::default();
        r.push(
            BodyRow {
                place: SumPlace {
                    root: 0,
                    steps: vec![field(1)],
                },
                lend: false,
                effect: None,
            },
            "mutates_at p.f".to_string(),
        );
        r.push(
            BodyRow {
                place: SumPlace {
                    root: 1,
                    steps: Vec::new(),
                },
                lend: true,
                effect: None,
            },
            "lends_mut q".to_string(),
        );
        r
    }

    #[test]
    fn covered_by_muts_and_lends() {
        let mut s = Summary::default();
        s.muts.push((IPlace::wild(IRoot::Param(0)), 0));
        s.lends.push(IPlace::root(IRoot::Param(1)));
        assert_eq!(check(rows(), &s), Ok(()));
    }

    #[test]
    fn a_missing_change_is_found() {
        let mut s = Summary::default();
        s.lends.push(IPlace::root(IRoot::Param(1)));
        // `p0.f0` does not cover `p0.f1`.
        let f0 = IStep::Step(field(0), ".f0".to_string());
        s.muts.push((IPlace::cut(IRoot::Param(0), vec![f0]), 0));
        assert_eq!(check(rows(), &s), Err("mutates_at p.f".to_string()));
    }

    #[test]
    fn a_lend_does_not_cover_a_change() {
        let mut s = Summary::default();
        s.muts.push((IPlace::wild(IRoot::Param(1)), 1));
        s.lends.push(IPlace::wild(IRoot::Param(0)));
        assert_eq!(check(rows(), &s), Err("mutates_at p.f".to_string()));
    }
}
