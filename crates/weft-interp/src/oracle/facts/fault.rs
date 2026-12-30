//! C6 (fault cover): a read of a freed cell has an error in the facts.
//!
//! The other checks of the oracle compare one event of the run with the
//! facts of one node. They do not see an event that the facts give to the
//! wrong node, or an invalidation that a later fact ends too early. C6
//! compares the result of the run with the result of the checker:
//!
//! - The oracle records the time of each free (`HeapEvent::Free`, also the
//!   old buffer of a `Vec` that the memory oracle moves) and, for each
//!   frame, the nodes of each location in the order of the run.
//! - A free is the end of the life of a cell ([`Heap::is_ended`]), not only
//!   the free of its slot: the end of the scope of a local keeps a copy
//!   value in the slot, and a weak handle keeps the slot of an `Rc` object
//!   after its last strong handle goes. A reference into such a cell
//!   dangles too: the heap records each access through a reference into
//!   it (`Heap::check_ref`), also in a display, the JSON text, a structural
//!   comparison and the receiver of a native function. A closure that reads a captured copy value
//!   after the scope of its local is not a fault.
//! - Each accessor of the heap records an access of a freed cell
//!   (`HeapEvent::Freed`), also when the access fails: a read or a write
//!   through a place, the elements of a buffer (a `Vec` or a slice: a
//!   display, the length, an iteration, an index, a comparison), and the
//!   target of a box or an `Rc` (a display, a comparison, the JSON text).
//! - When a tracked frame reads or writes a cell that an earlier op freed
//!   (a dangling reference), the oracle finds the frames that can hold the error: the
//!   frame of the read, the frames below it on the stack, and for a clause
//!   frame the frames of the continuation of its run (they are not on the
//!   stack while the clause runs). Of these, it keeps the frames that were
//!   alive at the free.
//! - The facts of one of these frames must give an error of memory safety
//!   (W0301 and the others of [`FaultFacts`]) at a node of the path of the
//!   run of the frame, from its node at the free to its current node. If no
//!   frame has one, the facts lose an event that the run shows. This is a
//!   failure.
//! - The message names the fact that is missing or wrong, on the frame whose
//!   facts invalidate a variable at the free (else a frame of the unit of
//!   the frame of the read): no `invalidated_at` at the node of the free, a
//!   `rebound_at` on the path that ends the invalidation, or no `uses` of an
//!   invalid variable on the path.
//!
//! A clean program never reads a freed cell, so C6 gives no failure on it.
//! A program that the checker rejects can read a freed cell (`--unchecked`):
//! C6 passes when the facts have the error on the path, or when the run went
//! through any node with such an error (for example in a callee that ended:
//! the callee stored the reference). Else, if the checker rejects the
//! program with another check (a rule of the summaries), C6 passes too and
//! counts the read (`fault_rejected`). For an accepted program the facts
//! have no error, so each read of a freed cell is a failure. C6 does not check a
//! read when it does not know the time of the free, or when no frame was
//! alive at the free; the report counts these reads (`fault_skipped`).
//! Without the memory oracle, a change of the length of a `Vec` does not
//! free its buffer, so C6 does not see a read through a reference into it.

use std::collections::{BTreeSet, HashMap, HashSet};

use weft_facts::{NodeId, VarId};

use super::{var_name, Comp, FactOracle, HeapEvent};
use crate::heap::Heap;
use crate::value::CellId;

/// The most locations that the oracle keeps in the history of one frame.
/// Past this, it drops the older half. A read whose free is older than the
/// history is not checked (`FactReport::fault_skipped`).
const HISTORY_MAX: usize = 4096;

/// The relations of the checker on the facts of one component that C6
/// reads.
#[derive(Clone, Debug, Default)]
pub(super) struct FaultFacts {
    /// The nodes of the errors of memory safety: `error(R, P)` (W0301), a
    /// use after a move or before a value (W0302, W0304), a change through
    /// an alias (W0312, W0402, W0703), a task conflict (W0405), and a
    /// reference that goes outside (W0203, W0204). Each one can stand for a
    /// read of a freed cell.
    errors: HashSet<NodeId>,
    /// `invalidated_at(R, P)`.
    invalidated: BTreeSet<(VarId, NodeId)>,
}

impl FaultFacts {
    /// The relations of the checker on the facts of `comp`.
    fn of(comp: &Comp) -> Self {
        let v = weft_check::rules::check(&comp.facts).violations;
        let mut errors: HashSet<NodeId> = HashSet::new();
        errors.extend(v.error.iter().map(|&(_, n)| n));
        errors.extend(v.use_after_move.iter().map(|&(_, n)| n));
        errors.extend(v.use_before_set.iter().map(|&(_, n)| n));
        errors.extend(v.alias_conflict.iter().map(|&(n, _, _)| n));
        errors.extend(v.shared_mutation.iter().map(|&(n, _)| n));
        errors.extend(v.unauthorized_mut.iter().map(|&(n, _)| n));
        errors.extend(v.task_conflict.iter().map(|&(_, n)| n));
        errors.extend(v.arg_outside.iter().map(|&(n, _, _)| n));
        errors.extend(v.ref_outside.iter().map(|&(n, _)| n));
        Self {
            errors,
            invalidated: weft_check::rules::invalidated_at(&comp.facts).unwrap_or_default(),
        }
    }
}

/// The C6 state of a run.
#[derive(Clone, Debug, Default)]
pub(super) struct Faults {
    /// The clock: it goes up by one at each change of location of a frame.
    clock: u64,
    /// The time of the free of each freed cell.
    freed: HashMap<CellId, u64>,
    /// For each frame: the time and the nodes of each location, in the
    /// order of the run.
    history: HashMap<u64, Vec<(u64, Vec<NodeId>)>>,
    /// The relations of the checker on each component that C6 used.
    facts: HashMap<usize, FaultFacts>,
    /// For each clause frame: the frames of the continuation of its run,
    /// the nearest (the frame that performs) first. These frames are not on
    /// the stack while the clause runs.
    sites: HashMap<u64, Vec<u64>>,
    /// Each node of each component that a frame of the run went to.
    seen: HashSet<(usize, NodeId)>,
    /// The frames of the continuation of the last clause run, for the next
    /// clause frame.
    pending: Option<Vec<u64>>,
}

impl Faults {
    /// Frame `uid` of component `ci` goes to the nodes `cur` (with the
    /// nodes of their location).
    pub(super) fn moved(&mut self, uid: u64, ci: usize, cur: &[NodeId]) {
        self.clock += 1;
        for &n in cur {
            self.seen.insert((ci, n));
        }
        let h = self.history.entry(uid).or_default();
        if h.len() >= HISTORY_MAX {
            h.drain(..HISTORY_MAX / 2);
        }
        h.push((self.clock, cur.to_vec()));
    }

    /// Frame `uid` ends.
    pub(super) fn left(&mut self, uid: u64) {
        self.history.remove(&uid);
        self.sites.remove(&uid);
    }

    /// A clause runs, and `frames` (the nearest first) wait in its
    /// continuation.
    pub(super) fn clause_run(&mut self, frames: Vec<u64>) {
        self.pending = Some(frames);
    }

    /// Frame `uid` starts. If it is the frame of a clause run, it takes the
    /// frames of the continuation of the run.
    pub(super) fn take_site(&mut self, uid: u64) {
        if let Some(fs) = self.pending.take() {
            self.sites.insert(uid, fs);
        }
    }

    /// The frames that can hold the error of a read of frame `uid`, the
    /// nearest first: the frame, the frames that ran it as a clause, and
    /// the same for each frame of `below`.
    fn candidates(&self, uid: u64, below: &[u64]) -> Vec<u64> {
        let mut out: Vec<u64> = Vec::new();
        let mut work: Vec<u64> = std::iter::once(uid).chain(below.iter().copied()).collect();
        work.reverse();
        while let Some(f) = work.pop() {
            if out.contains(&f) {
                continue;
            }
            out.push(f);
            if let Some(fs) = self.sites.get(&f) {
                work.extend(fs.iter().rev());
            }
        }
        out
    }

    /// Records the time of each free of `events`.
    pub(super) fn note(&mut self, events: &[HeapEvent]) {
        for e in events {
            if let HeapEvent::Free(c) = e {
                self.freed.entry(*c).or_insert(self.clock);
            }
        }
    }

    /// The part of the history of frame `uid` from the location of the time
    /// `t` to now, if the frame was alive at `t`.
    fn since(&self, uid: u64, t: u64) -> Option<&[(u64, Vec<NodeId>)]> {
        let h = self.history.get(&uid)?;
        let k = h.iter().rposition(|(at, _)| *at <= t)?;
        h.get(k..)
    }
}

impl FactOracle {
    /// C6 for the accesses `events` of an op of frame `uid`: each read or
    /// write of a cell that an earlier op freed. `below` has the tracked frames below
    /// the frame on its stack, the nearest first. A cell that the op itself
    /// freed (the old buffer of a `Vec` that the memory oracle moves) is not
    /// a fault.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_faults(
        &mut self,
        uid: u64,
        below: &[u64],
        heap: &Heap,
        events: &[HeapEvent],
    ) -> Result<(), String> {
        if !self.frames.contains_key(&uid) {
            return Ok(());
        }
        // The freed cells that the op reads or writes, each once: a read of
        // a place (`Read`), and each access of the value of a freed cell
        // (`Freed`: the elements of a buffer, the target of a box).
        let mut cells: Vec<CellId> = Vec::new();
        for e in events {
            // A read of a place counts if the slot of its cell is free. An
            // access through a reference (`Freed`) counts also if the life
            // of the cell ended while its slot stays (a local with a copy
            // value after its scope, or an `Rc` object that a weak handle
            // keeps): the heap records it only for a reference.
            let (c, freed) = match e {
                HeapEvent::Read(p) => (
                    p.cell,
                    heap.slot(p.cell)
                        .is_ok_and(|x| x.kind == crate::heap::SlotKind::Free),
                ),
                HeapEvent::Freed(c) => (*c, heap.is_ended(*c)),
                _ => continue,
            };
            let this_op = events
                .iter()
                .any(|x| matches!(x, HeapEvent::Free(f) if *f == c));
            if freed && !this_op && !cells.contains(&c) {
                cells.push(c);
            }
        }
        for c in cells {
            self.check_fault(uid, below, c)?;
        }
        Ok(())
    }

    /// C6: frame `uid` reads freed cell `cell`, which an earlier op freed.
    /// `below` has the tracked frames below the frame on its stack, the
    /// nearest first.
    ///
    /// # Errors
    ///
    /// The message of a failure: the facts give no error for the read.
    pub(super) fn check_fault(
        &mut self,
        uid: u64,
        below: &[u64],
        cell: CellId,
    ) -> Result<(), String> {
        self.report.faults += 1;
        let Some(&t) = self.faults.freed.get(&cell) else {
            self.report.fault_skipped += 1;
            return Ok(());
        };
        // Each frame that was alive at the free, with its component and the
        // node groups of its path since the free.
        let mut alive: Vec<(u64, usize, Vec<Vec<NodeId>>)> = Vec::new();
        for u in self.faults.candidates(uid, below) {
            let (Some(h), Some(ci)) =
                (self.faults.since(u, t), self.frames.get(&u).map(|f| f.comp))
            else {
                continue;
            };
            if self.comps.get(ci).is_none() {
                continue;
            }
            alive.push((u, ci, h.iter().map(|(_, cur)| cur.clone()).collect()));
        }
        if alive.is_empty() {
            self.report.fault_skipped += 1;
            return Ok(());
        }
        // The facts see the fault if one such frame has an error on its
        // path: the error can be in the caller of the frame of the read, or
        // at the site of its clause.
        for (_, ci, path) in &alive {
            let Some(comp) = self.comps.get(*ci) else {
                continue;
            };
            let ff = self
                .faults
                .facts
                .entry(*ci)
                .or_insert_with(|| FaultFacts::of(comp));
            if path.iter().flatten().any(|n| ff.errors.contains(n)) {
                return Ok(());
            }
        }
        // A rejected program: the run went through a node with an error of
        // memory safety, in any frame (also a frame that ended, such as a
        // callee that stored the reference). C6 does not judge which error
        // is the one of this read. An accepted program has no such node, so
        // this does not weaken C6 for it.
        let mut comps: Vec<usize> = self.faults.seen.iter().map(|&(ci, _)| ci).collect();
        comps.sort_unstable();
        comps.dedup();
        for ci in comps {
            let Some(comp) = self.comps.get(ci) else {
                continue;
            };
            let ff = self
                .faults
                .facts
                .entry(ci)
                .or_insert_with(|| FaultFacts::of(comp));
            if ff
                .errors
                .iter()
                .any(|&n| self.faults.seen.contains(&(ci, n)))
            {
                return Ok(());
            }
        }
        // The checker rejects the program with another check (for example a
        // rule of the summaries, not of the facts): the facts do not lose
        // the error of the program.
        if self.input.rejected == Some(true) {
            self.report.fault_rejected += 1;
            return Ok(());
        }
        // The frame to name: the first one whose facts invalidate a variable
        // at the free, else the first one of the unit of the frame of the
        // read (its facts name the holder of the reference), else the first.
        let unit = self
            .frames
            .get(&uid)
            .and_then(|f| self.comps.get(f.comp))
            .map(|c| c.unit);
        let gen_at = |ci: usize, path: &[Vec<NodeId>]| -> bool {
            let first = path.first().map_or(&[][..], Vec::as_slice);
            self.faults
                .facts
                .get(&ci)
                .is_some_and(|ff| ff.invalidated.iter().any(|(_, n)| first.contains(n)))
        };
        let pick = alive
            .iter()
            .position(|(_, ci, p)| gen_at(*ci, p))
            .or_else(|| {
                alive
                    .iter()
                    .position(|(_, ci, _)| self.comps.get(*ci).map(|c| c.unit) == unit)
            })
            .unwrap_or(0);
        let Some((j, ci, path)) = alive.get(pick) else {
            return Ok(());
        };
        let (Some(comp), Some(ff)) = (self.comps.get(*ci), self.faults.facts.get(ci)) else {
            return Ok(());
        };
        let text = |g: &[NodeId]| -> String {
            g.iter()
                .map(|&n| comp.node_text(n))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let at_free = path.first().map_or_else(String::new, |g| text(g));
        let now = path.last().map_or_else(String::new, |g| text(g));
        let who = if *j == uid {
            String::new()
        } else {
            " (the frame of the read started after the free; this frame runs it, is below it or waits in the continuation of its clause, and was alive then)".to_string()
        };
        let others = if alive.len() > 1 {
            format!(" The oracle also looked at {} other frame(s) that were alive at the free, and they have no error either.", alive.len() - 1)
        } else {
            String::new()
        };
        Err(format!(
            "fact oracle (C6): in `{}` at {now}{who}, the run reads a freed cell (a dangling reference). The cell was freed while the frame was at {at_free}, and the facts give no error of memory safety on the path of the run from there: {}.{others}",
            comp.facts.name,
            diagnose(comp, &ff.invalidated, path),
        ))
    }
}

/// The fact that is missing or wrong, for a read of a freed cell whose free
/// was at the first nodes of `path` (the path of the run of the judged
/// frame) and that the facts do not see.
fn diagnose(comp: &Comp, invalidated: &BTreeSet<(VarId, NodeId)>, path: &[Vec<NodeId>]) -> String {
    let name = |v: VarId| format!("{} ({v})", var_name(&comp.facts, v));
    let Some(first) = path.first() else {
        return "the run has no path".to_string();
    };
    let mut live: Vec<(VarId, NodeId)> = invalidated
        .iter()
        .filter(|(_, n)| first.contains(n))
        .copied()
        .collect();
    if live.is_empty() {
        let places = |rel: &Vec<Vec<weft_facts::PlaceId>>| -> String {
            let ps: Vec<String> = first
                .iter()
                .flat_map(|n| rel.get(n.index()).cloned().unwrap_or_default())
                .map(|p| format!("`{}`", comp.facts.place(p).display))
                .collect();
            if ps.is_empty() {
                "none".to_string()
            } else {
                ps.join(", ")
            }
        };
        return format!(
            "no variable has `invalidated_at` at the node of the free (it has `frees_at` {} and `mutates_at` or `lends_mut` {}): the facts lose the free, or the `points_into` place of the variable that holds the reference",
            places(&comp.frees),
            places(&comp.changes),
        );
    }
    // The nodes of the path in the order of the run. The invalidation of a
    // variable flows from its node along the path, up to a `rebound_at`.
    let mut flat: Vec<NodeId> = Vec::new();
    for &n in path.iter().flatten() {
        if !flat.contains(&n) {
            flat.push(n);
        }
    }
    live.sort_by_key(|&(v, _)| v);
    live.dedup_by_key(|&mut (v, _)| v);
    let mut parts: Vec<String> = Vec::new();
    for &(v, g) in &live {
        let from = flat.iter().position(|&n| n == g).unwrap_or(0);
        let mut ended = None;
        let mut used = None;
        for &n in flat.iter().skip(from + 1) {
            if used.is_none() && comp.facts.uses.contains(&(v, n)) {
                used = Some(n);
            }
            if comp.facts.rebound_at.contains(&(v, n)) {
                ended = Some(n);
                break;
            }
        }
        parts.push(match (ended, used) {
            (Some(x), _) => format!(
                "`invalidated_at({}, {})`, and `rebound_at({}, {})` ends it, but the reference that the run reads is older than the free",
                name(v),
                comp.node_text(g),
                name(v),
                comp.node_text(x)
            ),
            (None, Some(u)) => format!(
                "`invalidated_at({}, {})` and `uses({}, {})`, but no `cfg_edge` path of the facts takes the invalidation there",
                name(v),
                comp.node_text(g),
                name(v),
                comp.node_text(u)
            ),
            (None, None) => format!(
                "`invalidated_at({}, {})`, but no node of the path after it has a `uses` of the variable: the facts lose the use",
                name(v),
                comp.node_text(g)
            ),
        });
    }
    let out = format!("the facts give {}", parts.join("; "));
    out
}
