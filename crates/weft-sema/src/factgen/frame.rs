//! The frame of a component: the tables that map its IR to its facts, in
//! Datalog syntax (`weft facts --frame`, Track M stage M4, ADR 0018).
//!
//! The Lean relation `FactsOf` (`proofs/lean/Weft/Facts/FactsOf.lean`) reads
//! the IR, the facts and these tables, and checks the templates of
//! `docs/ir.md` 6.4 that it states. The tables are not facts of the spec: no
//! rule of `spec/weft.dl` reads them.
//!
//! - `frame_node(n, body, block, at, "phase", dest)`: node `n` is the node
//!   of the IR location (`at` is the statement index, or `4294967295` for
//!   the terminator) in this phase, for this abort destination (`0` is the
//!   normal path).
//! - `frame_owner(v, body, local)`: variable `v` holds a part of the value of
//!   the local (`S`, `H`, `U` and `C` variables, and the versions of a part).
//! - `frame_root(p, body, local)`: place `p` is the root of the value of the
//!   local.
//! - `frame_reached(body, block)`: the templates of the block ran: the
//!   analysis has a state at its entry. A block with no state gets no facts
//!   but its edges (for example the code after a `perform` whose clause
//!   never resumes). The blocks of all components of the program are in
//!   each component, so a body that two components share is reached if one
//!   of them reaches it.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Write as _;

use super::vars::VarKey;
use super::Component;

thread_local! {
    /// The blocks whose templates ran, while a [`RecordReached`] lives.
    static REACHED: RefCell<Option<BTreeSet<(u32, u32)>>> = const { RefCell::new(None) };
}

/// Records the blocks whose templates run (`frame_reached`) until the value
/// drops.
#[derive(Debug)]
pub struct RecordReached {
    old: Option<BTreeSet<(u32, u32)>>,
}

impl RecordReached {
    /// Starts to record.
    #[must_use]
    pub fn enter() -> Self {
        Self {
            old: REACHED.with(|c| c.replace(Some(BTreeSet::new()))),
        }
    }

    /// The blocks that the templates reached since [`RecordReached::enter`],
    /// as `(body, block)`.
    #[must_use]
    pub fn reached(&self) -> BTreeSet<(u32, u32)> {
        REACHED.with(|c| c.borrow().clone().unwrap_or_default())
    }
}

impl Drop for RecordReached {
    fn drop(&mut self) {
        let old = self.old.take();
        REACHED.with(|c| *c.borrow_mut() = old);
    }
}

/// Notes that the templates of block `block` of body `body` run.
pub(super) fn note_reached(body: weft_ir::BodyId, block: weft_ir::BlockId) {
    REACHED.with(|c| {
        if let Some(set) = c.borrow_mut().as_mut() {
            set.insert((body.0, block.0));
        }
    });
}

/// The frame lines of component `c`, sorted, one table after the other.
/// `reached` is the set of [`RecordReached::reached`].
pub fn frame_text(c: &Component, reached: &BTreeSet<(u32, u32)>) -> String {
    let e = &c.emitted;
    let mut nodes = BTreeSet::new();
    for (k, n) in e.table.iter() {
        let phase = match k.phase {
            super::nodes::Phase::Task(i) => format!("task {i}"),
            p => p.name().to_string(),
        };
        nodes.insert((n.0, k.body.index(), k.block.index(), k.at, phase, k.dest));
    }
    let mut owners = BTreeSet::new();
    for key in e.vars.keys() {
        let owner = match key {
            VarKey::S(b, l) | VarKey::C(b, l) => Some((*b, *l)),
            VarKey::H(b, p) | VarKey::U(b, p) => Some((*b, p.local)),
            _ => None,
        };
        if let (Some((b, l)), Some(v)) = (owner, e.vars.get(key)) {
            owners.insert((v.0, b.index(), l.index()));
        }
    }
    for part in &e.parts {
        let (b, l) = part.key;
        for v in &part.vars {
            owners.insert((v.0, b.index(), l.index()));
        }
    }
    let roots: BTreeSet<(u32, usize, usize)> = e
        .roots
        .local_roots()
        .map(|((b, l), p)| (p.0, b.index(), l.index()))
        .collect();
    let mut out = String::new();
    for (n, b, blk, at, phase, dest) in nodes {
        let _ = writeln!(
            out,
            "frame_node(n{n}, {b}, {blk}, {at}, {phase:?}, {dest})."
        );
    }
    for (v, b, l) in owners {
        let _ = writeln!(out, "frame_owner(v{v}, {b}, {l}).");
    }
    for (p, b, l) in roots {
        let _ = writeln!(out, "frame_root(p{p}, {b}, {l}).");
    }
    let bodies: BTreeSet<u32> = e.table.iter().map(|(k, _)| k.body.0).collect();
    for (b, blk) in reached.iter().filter(|(b, _)| bodies.contains(b)) {
        let _ = writeln!(out, "frame_reached({b}, {blk}).");
    }
    out
}
