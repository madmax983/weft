//! The proof certificates of the program that `weft check` checks (track P,
//! gap 1 and stage L4; `docs/plan/core-ir.md` 6, "Gap 1 as built" and
//! "Effects certificate in weft check as built").
//!
//! For each component of the `ir` pipeline, the glue of sema builds the
//! mirror of each body: the entry body, each closure body and each clause
//! body. The mirrors read the facts of the component before the prune step
//! of stage C1.4. The certificates first make sure that the pruned facts
//! are the facts that the checker saw. Each body then gets two
//! certificates:
//!
//! - the borrowing certificate (W0301). The glue is
//!   `weft_sema::factgen::embed::mirrors`, with the gen sets of the checker
//!   ([`crate::rules::invalidated_at`]), not those of the spec. Two verified
//!   functions run on the mirror: `weft_verified::ir_embed::embed_errors`
//!   (the facts fit the instructions) and `weft_verified::ir_embed::accepts`
//!   (no node uses a variable in the fixpoint of the facts). If both pass,
//!   `thm_ir_w0301_no_ub_checked` of `proofs/link` applies to the body: no
//!   run of its B1 CFG has a use of an invalid reference, from each start
//!   state that gives each reference parameter one of its groups. A third
//!   verified function validates the glue: `weft_verified::ir_refine::refines`
//!   compares the mirror with the W0301 facts of the component
//!   ([`fact_graph`], `factgen::embed::refinement`). If it
//!   fails, the body is outside ([`REFINE_FAILS`]). A mirror can borrow
//!   through an `Rc` handle (B1rc). Then the verified
//!   `weft_verified::ir_rc::rc_ok` checks its `rc` table, and
//!   `thm_ir_rc_no_ub` of `proofs/link` applies: no run with shared `rc`
//!   objects has a use of an invalid reference. If `rc_ok` fails, the body
//!   is outside ([`RC_FAILS`]). The glue puts some
//!   nodes in no island, so no mirror has them.
//!   `weft_verified::ir_refine::ir_rest` computes the W0301 errors at these
//!   nodes directly on the facts. If one is there, each body is outside
//!   ([`REST_FAILS`]). If all pass, `thm_glue_w0301` of `proofs/link` adds:
//!   the facts of the checker have no W0301 error in the body or at a node
//!   in no body;
//! - the effects certificate (W0302, W0501, W0502, W0503, W0601, W0602).
//!   The glue is `weft_sema::factgen::eff_embed::eff_mirrors`. The verified
//!   function `weft_verified::eff_embed::eff_check` runs on the mirror. If
//!   it passes, `thm_eff_sound` of `proofs/link` applies to the mirror: each
//!   linear value is consumed once (E1, E2), an abort ends only linear
//!   values with `on abort` (E3), a `once` continuation resumes at most once
//!   (E4), a `multi` copy has no live linear value (E5), and no run gets
//!   stuck. A second verified function validates the glue:
//!   `weft_verified::eff_refine::eff_refines` compares the mirror with the
//!   facts mirror of the flow analyses ([`flow_facts`]) under the map
//!   `weft_sema::factgen::eff_embed::eff_refinement`. If it fails, the body
//!   is outside ([`EFF_REFINE_FAILS`]). The glue cuts some nodes from the
//!   islands (a `Copy` node, a node of an abort path), so no mirror has
//!   them. `weft_verified::eff_refine::eff_rest` computes the errors at
//!   these nodes directly on the facts. If one is there, each body is
//!   outside ([`EFF_REST_FAILS`]). `weft_verified::eff_refine::flow_wf`
//!   checks the precondition of the two checks first ([`FLOW_WF_FAILS`]).
//!   The mirror has a token for most affine values and `once` values, and
//!   a slot for each linear value. The model decides `use_after_move`
//!   (W0302, W0501, W0502) of a token, of a continuation and of a linear
//!   value with a slot, and `live_across_multi` (W0503, all three rules)
//!   of a token (`thm_eff_moves_model` of `proofs/link`).
//!   `weft_verified::eff_refine::eff_moves_rest` checks the other pairs
//!   (a value with no slot in the frame of the node) directly on the facts
//!   at each node of the body ([`EFF_MOVES_FAILS`]); `eff_rest` checks
//!   them at the nodes in no body. If all pass, `thm_glue_tokens` of
//!   `proofs/link` adds: the facts of the checker have no W0601, W0602,
//!   W0501, W0302, W0502 or W0503 error in the body or at a node in no
//!   body. For the pairs of `eff_moves_rest` this is a check of the spec
//!   rules on the facts, not a proof on the model.
//!
//! Three checks of `weft_verified::glue` remove inputs that the theorems
//! took from glue code that is not verified:
//!
//! - the gen sets: `glue::gens_exact` compares the gen sets of the checker
//!   in the W0301 facts with the rule `invalidated_at` of the spec on the
//!   input relations ([`GENS_FAIL`]);
//! - the cover: `glue::ir_cover` and `glue::eff_cover` compute the nodes in
//!   a body from the maps of the bodies, so each node is in a map or is
//!   checked by `ir_rest` (`eff_rest`);
//! - the prune step: `glue::ir_same_verdict` and `glue::eff_same_verdict`
//!   compare the errors of the spec, for each variable, on the facts before
//!   and after the prune step ([`PRUNE_W0301`], [`PRUNE_EFFECTS`]).
//!
//! The flat forms of the facts that the verified checks read are verified
//! copies of the rows of the facts (`FnFacts::rows`,
//! `weft_verified::copies`): [`fact_graph`], [`flow_facts`], the input
//! relations of `invalidated_at` and the map of each body. If a copy fails
//! (an index out of range), each body of the component is outside
//! ([`ROWS_FAIL`], [`MAP_FAILS`]). `thm_copies_w0301_pruned` and
//! `thm_copies_effects_pruned` of `proofs/link` (`copies_link.rs`) state
//! the theorems below on the rows.
//!
//! With them, `thm_glue_w0301_pruned` and `thm_glue_effects_pruned` of
//! `proofs/link` (`glue_link.rs`) apply: when each body of a component is
//! proved, the facts that the checker reports on have no W0301, W0302,
//! W0501, W0502, W0503, W0601 or W0602 error of the spec.
//!
//! A body is proved when both certificates hold.
//!
//! The verified functions `weft_verified::cert::borrowing_cert` and
//! `weft_verified::cert::effects_cert` run all the verified checks above,
//! in order, on the inputs that this module gives them: the rows of the
//! facts, the gen sets of the checker, the mirrors, the maps and the stores
//! of the IR. Their postconditions give the hypotheses of the theorems of
//! `proofs/link` (`cert_link.rs`: `thm_cert_borrowing_body`,
//! `thm_cert_borrowing_rc`, `thm_cert_borrowing_all`,
//! `thm_cert_effects_body`, `thm_cert_effects_all`) for each body with the
//! verdict `Proved`. This module gives a body the status `Ok` only for that
//! verdict (item T12 of `docs/plan/trusted-base.md`). It only chooses the
//! kind and the text of the other statuses.
//!
//! The certificates cost a second build of the IR and of the facts, so they
//! run only on request (`weft check --proof-coverage`, `--require-proof`).

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{FnFacts, NodeId, VarId, Violations};
use weft_syntax::ast::Span;
use weft_syntax::diag::{Code, Diagnostic};
use weft_verified::cert::{
    borrowing_cert, effects_cert, BorrowBody, BorrowFail, BorrowVerdict, EffBody, EffFail,
    EffVerdict,
};
use weft_verified::eff_embed::EffError;
use weft_verified::ir_refine::FactGraph;

/// The reason of a body whose mirror does not say what the facts of the
/// checker say (the translation validation of the glue fails).
pub const REFINE_FAILS: &str = "the mirror does not refine the facts of the checker";

/// The reason of a body with a load whose held reference the verified
/// check `ir_held::held_ok` does not find as the value of the last store
/// into the slot on each path to the load.
pub const HELD_FAILS: &str = "a load whose held reference is not the last store into its slot";

/// The reason of a body with a home that is not the root of the owner of
/// its variable of the facts.
///
/// The verified check `ir_held::homes_owned` fails (trusted-base item T5).
pub const OWNERS_FAIL: &str = "a home of a variable that is not the root of its owner in the facts";

/// The reason of a body whose pairs of the glue give two homes to one
/// mirror variable (the verified `ir_held::mirror_homes` fails).
pub const HOMES_FAIL: &str = "the variables of the facts of a mirror variable have different homes";

/// The reason of a body whose stores of the IR do not fit the mirror (the
/// verified check `ir_stores::stores_ok`).
///
/// A store into the storage of a root that a load reads is at a node that
/// binds no variable with that home and does not change the root, or a
/// binding of a variable with that home is no store of the IR.
pub const STORES_FAILS: &str =
    "a store of the IR into the slot of a load that the mirror does not explain";

/// The reason of a body with a store through a reference whose variable
/// of the mirror does not fit the facts (the verified check
/// `ir_stores::via_ok`).
///
/// The facts change a root at the node of the store, but the groups of the
/// variable that the glue chose for the store do not have that root.
pub const VIA_FAILS: &str =
    "a store through a reference can change a root that its variable of the mirror does not have";

/// The reason of a body that moves an `Rc` handle that it borrows through.
///
/// The check is `weft_verified::ir_rc::rc_moves_ok`. B1rc has no move of a
/// handle: in its run the moved handle keeps its object, but the new owner
/// can free it. A move at a call with a mutable argument that is a
/// reference to the handle itself is in B1rc: the call can take the object
/// away (`fp_handle`).
pub const RC_MOVED: &str = "a move of an `Rc` handle that the body borrows through";

/// The reason of a body whose mirror borrows through an `Rc` handle, when
/// the conditions of B1rc (`weft_verified::ir_rc::rc_ok`) do not hold.
pub const RC_FAILS: &str = "a borrow through an `Rc` handle that B1rc does not cover";

/// The reason of a body of a component with a W0301 error at a node in no
/// body: a node that the glue puts in no island (`ir_rest`).
pub const REST_FAILS: &str = "a W0301 error is at a node that is in no mirror";

/// The reason of a body whose effects mirror does not hold the linear
/// values and the continuation state of the facts of the checker (the
/// translation validation of the effects glue fails).
pub const EFF_REFINE_FAILS: &str =
    "the effects mirror does not hold the state of the facts of the checker";

/// The reason of a body with a linear value whose `on abort` comes from a
/// type argument (a `Task<T>` handle) that the effects check fails on when
/// the value has no `on abort` (`strict_abort`).
pub const EFF_GENERIC_ABORT: &str = "a linear value whose flags depend on a type parameter";

/// The reason of a body of a component with an effects error at a node in
/// no body: a node that the glue cuts from the islands (`eff_rest`).
pub const EFF_REST_FAILS: &str = "an effects error is at a node that is in no effects mirror";

/// The reason of a body with a use after move or a value live across
/// `multi` at a node of the body that the model does not decide
/// (`eff_moves_rest`).
///
/// These are W0302, W0501, W0502 and W0503 of a value with no slot in the
/// frame of the node. The mirror does not decide them, so the certificate
/// checks them directly on the facts.
pub const EFF_MOVES_FAILS: &str =
    "the facts have a use after move or a value live across `multi` at a node of the body";

/// The reason of the bodies of a component whose facts mirror of the flow
/// analyses has an index out of range (`flow_wf`).
pub const FLOW_WF_FAILS: &str = "the facts mirror of the flow analyses has an index out of range";

use crate::driver::Checked;
use crate::rules::{invalidated_at, try_check, Report};

/// The reason of the bodies of a component whose gen sets of W0301 are not
/// the rule `invalidated_at` of the spec on the input relations
/// (`glue::gens_exact`).
pub const GENS_FAIL: &str =
    "the gen sets of the checker are not the rule invalidated_at of the spec";

/// The reason of the bodies of a component whose facts have a W0301 error
/// of the spec for other variables after the prune step
/// (`glue::ir_same_verdict`).
pub const PRUNE_W0301: &str =
    "the W0301 verdict of the spec differs before and after the prune step";

/// The reason of the bodies of a component whose facts mirror has an
/// effects error of the spec for other variables after the prune step
/// (`glue::eff_same_verdict`).
pub const PRUNE_EFFECTS: &str =
    "the effects verdict of the spec differs before and after the prune step";

/// The reason of the bodies of a component with a fact that has an index
/// out of range, so that a verified copy of the facts fails
/// (`copies::fact_graph`, `copies::flow_facts`).
pub const ROWS_FAIL: &str = "a fact of the checker has an index out of range for its verified copy";

/// The facts mirror of the flow analyses of the facts `f`.
///
/// These are the facts on
/// which the checker computes W0601, W0602 and W0501, and on which the
/// translation validation of the effects mirror runs. It is the verified
/// copy of the rows of `f` (`copies::flow_facts`). `None` if a node of
/// `may_abort` or `multi_at` is out of range.
#[must_use]
pub fn flow_facts(f: &FnFacts) -> Option<weft_verified::flows::FlowFacts> {
    crate::flows::mirror(f)
}

/// The reason of the bodies of a component whose map of a body names a node
/// out of range, so that the verified copy of the map fails
/// (`copies::body_map`).
pub const MAP_FAILS: &str = "the map of a body names a node out of range";

/// The W0301 facts of the facts `f` with the gen sets `gen`.
///
/// The form is the flat form of `weft_verified::ir_refine`. It is the verified copy of the rows
/// of `f` and of `gen` (`copies::fact_graph`, `spec_graph_of`): a node has
/// a successor, a rebound variable, a use or a gen fact exactly when the
/// rows have it. `None` if a row has an index out of range.
#[must_use]
pub fn fact_graph(f: &FnFacts, gen: &BTreeSet<(VarId, NodeId)>) -> Option<FactGraph> {
    let gen: Vec<(usize, usize)> = gen.iter().map(|&(v, n)| (v.index(), n.index())).collect();
    weft_verified::copies::fact_graph(&f.rows(), &gen)
}

/// A proof certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cert {
    /// The borrowing certificate: W0301.
    Borrowing,
    /// The effects certificate: W0302, W0501, W0502, W0503, W0601 and W0602.
    Effects,
}

impl Cert {
    /// The two certificates, in the order of the reports.
    pub const ALL: [Self; 2] = [Self::Borrowing, Self::Effects];

    /// The name, as one word: `borrowing` or `effects`.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Borrowing => "borrowing",
            Self::Effects => "effects",
        }
    }

    /// The rules that the certificate proves, as text.
    pub const fn rules(self) -> &'static str {
        match self {
            Self::Borrowing => "W0301",
            Self::Effects => "the effects rules (W0302, W0501, W0502, W0503, W0601, W0602)",
        }
    }

    /// The errors of the checker that agree with a failed certificate, as
    /// text.
    pub const fn errors(self) -> &'static str {
        match self {
            Self::Borrowing => "W0301",
            Self::Effects => "an effects error",
        }
    }
}

/// Why a body has no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unproved {
    /// The body has no mirror: it is outside the fragment of the embedding,
    /// or the glue cannot build the mirror. The text tells why.
    Outside(String),
    /// The mirror fails the embedding check, and the checker rejects the
    /// function with W0301. The checker and the proof agree: the body can
    /// use an invalid reference.
    Rejected(String),
    /// The mirror fails the embedding check, but the checker finds no W0301
    /// error in the function. The checker and the proof disagree: this is a
    /// bug of the checker or of the glue.
    Disagreement(String),
}

impl Unproved {
    /// The reason, as text.
    pub fn reason(&self) -> &str {
        match self {
            Self::Outside(r) | Self::Rejected(r) | Self::Disagreement(r) => r,
        }
    }

    /// The kind, as one word: `outside`, `rejected` or `disagreement`.
    pub const fn kind(&self) -> &'static str {
        match self {
            Self::Outside(_) => "outside",
            Self::Rejected(_) => "rejected",
            Self::Disagreement(_) => "disagreement",
        }
    }
}

/// The proof status of one body for one certificate.
pub type Status = Result<(), Unproved>;

/// The proof of one body: the status of each certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyProof {
    /// The status of the borrowing certificate (W0301).
    pub borrowing: Status,
    /// The status of the effects certificate.
    pub effects: Status,
}

impl BodyProof {
    /// A body with the same status for the two certificates.
    fn both(s: &Status) -> Self {
        Self {
            borrowing: s.clone(),
            effects: s.clone(),
        }
    }

    /// The status of certificate `cert`.
    pub const fn status(&self, cert: Cert) -> &Status {
        match cert {
            Cert::Borrowing => &self.borrowing,
            Cert::Effects => &self.effects,
        }
    }

    /// True if the two certificates hold for the body.
    pub const fn proved(&self) -> bool {
        self.borrowing.is_ok() && self.effects.is_ok()
    }

    /// The certificates that do not hold, with the reasons.
    pub fn unproved(&self) -> impl Iterator<Item = (Cert, &Unproved)> {
        Cert::ALL
            .into_iter()
            .filter_map(|c| self.status(c).as_ref().err().map(|u| (c, u)))
    }
}

/// The proof of one function: a component of the `ir` pipeline, with its
/// bodies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnProof {
    /// The index of the function in `Analysis::bodies`.
    pub index: usize,
    /// The function name.
    pub name: String,
    /// The unit of the function.
    pub unit: usize,
    /// The span of the entry node of the function.
    pub span: Span,
    /// The proof of each body: the entry body first, then the closure and
    /// clause bodies.
    pub bodies: Vec<BodyProof>,
}

impl FnProof {
    /// True if each certificate holds for each body of the function.
    pub fn proved(&self) -> bool {
        self.bodies.iter().all(BodyProof::proved)
    }

    /// The count of bodies for which certificate `cert` holds.
    pub fn proved_by(&self, cert: Cert) -> usize {
        self.bodies
            .iter()
            .filter(|b| b.status(cert).is_ok())
            .count()
    }

    /// The count of bodies for which the two certificates hold.
    pub fn proved_bodies(&self) -> usize {
        self.bodies.iter().filter(|b| b.proved()).count()
    }

    /// The first body and certificate with no proof, with its index. A
    /// disagreement comes first. Then a body outside a proof, then a body
    /// that the checker rejects. For one body, the borrowing certificate
    /// comes before the effects certificate.
    pub fn first_unproved(&self) -> Option<(usize, Cert, &Unproved)> {
        let find = |want: fn(&Unproved) -> bool| {
            self.bodies
                .iter()
                .enumerate()
                .find_map(|(k, b)| b.unproved().find(|(_, u)| want(u)).map(|(c, u)| (k, c, u)))
        };
        find(|u| matches!(u, Unproved::Disagreement(_)))
            .or_else(|| find(|u| matches!(u, Unproved::Outside(_))))
            .or_else(|| find(|_| true))
    }
}

/// The class of a body in the account of the soundness gap (track P).
///
/// A body with no proof is a gap only if the checker accepts its function.
/// A body counts as correctly refused only when the checker reports an
/// error in its own function ([`fn_has_error`]): an error diagnostic in its
/// declaration, or a violation in the report of the checker on its facts.
/// An error in another function of the program does not count: the
/// function can be in another program with no such error.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum GapClass {
    /// The two certificates hold.
    Proved,
    /// A certificate fails, and the checker reports an error in the
    /// function of the body. Examples: a rule of a certificate (W0301, an
    /// effects error), a type error (no IR), W0313 or W0314 (a task or a
    /// fork branch that resumes a continuation of this task).
    Refused,
    /// A certificate fails, the function has no error, and another
    /// function of the program has one. This is a gap.
    FnCleanProgramRejected,
    /// A certificate fails, and the program has no error. This is a gap.
    ProgramClean,
}

impl GapClass {
    /// The four classes, in order.
    pub const ALL: [Self; 4] = [
        Self::Proved,
        Self::Refused,
        Self::FnCleanProgramRejected,
        Self::ProgramClean,
    ];

    /// True for a class of the soundness gap: no proof, and the checker
    /// accepts the function.
    pub const fn is_gap(self) -> bool {
        matches!(self, Self::FnCleanProgramRejected | Self::ProgramClean)
    }

    /// The name, as text.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Refused => "correctly refused",
            Self::FnCleanProgramRejected => "gap: function clean, program rejected",
            Self::ProgramClean => "gap: program clean",
        }
    }
}

/// The span of the declaration of body `i` of `c`, with its unit
/// ([`crate::driver::decl_span`]).
fn decl_span(c: &Checked, i: usize) -> Option<(usize, Span)> {
    crate::driver::decl_span(&c.analysis, i)
}

/// True if the checker reports an error in body `i` of `c` (the function
/// or the test): an error diagnostic in its declaration, or a violation in
/// the report of the checker on the facts of the body.
///
/// The facts of a function can hold a copy of a callee (plan stage R0k-a).
/// A violation in that copy is an error of the function: its run runs the
/// copy. The diagnostic points into the declaration of the callee, but
/// each violation of a report has an error diagnostic
/// (`driver::cover`), so the checker rejects the function.
#[must_use]
pub fn fn_has_error(c: &Checked, i: usize) -> bool {
    if c.reports
        .get(i)
        .is_some_and(|r| !crate::bridge::violation_keys(&r.violations).is_empty())
    {
        return true;
    }
    let Some((unit, span)) = decl_span(c, i) else {
        return false;
    };
    c.diags.iter().any(|d| {
        d.severity == weft_syntax::diag::Severity::Error
            && d.unit == unit
            && span.lo <= d.span.lo
            && d.span.lo < span.hi
    })
}

/// The proof coverage of a checked program.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    /// One entry for each function that the checker checked, in the order
    /// of `Analysis::bodies`.
    pub functions: Vec<FnProof>,
}

impl Coverage {
    /// The count of all bodies.
    fn all_bodies(&self) -> usize {
        self.functions.iter().map(|f| f.bodies.len()).sum()
    }

    /// The count of bodies for which the two certificates hold, and the
    /// count of all bodies.
    pub fn bodies(&self) -> (usize, usize) {
        let proved = self.functions.iter().map(FnProof::proved_bodies).sum();
        (proved, self.all_bodies())
    }

    /// The count of bodies for which certificate `cert` holds, and the count
    /// of all bodies.
    pub fn bodies_by(&self, cert: Cert) -> (usize, usize) {
        let proved = self.functions.iter().map(|f| f.proved_by(cert)).sum();
        (proved, self.all_bodies())
    }

    /// The count of functions with a proof of each certificate for each
    /// body, and the count of all functions.
    pub fn functions(&self) -> (usize, usize) {
        let proved = self.functions.iter().filter(|f| f.proved()).count();
        (proved, self.functions.len())
    }

    /// The class of each body of each function: the index of the function
    /// in [`Coverage::functions`], the index of the body and the class.
    pub fn classes(&self, c: &Checked) -> Vec<(usize, usize, GapClass)> {
        let clean = c.ok();
        let mut out = Vec::new();
        for (j, f) in self.functions.iter().enumerate() {
            let refused = fn_has_error(c, f.index);
            for (k, b) in f.bodies.iter().enumerate() {
                let class = if b.proved() {
                    GapClass::Proved
                } else if refused {
                    GapClass::Refused
                } else if clean {
                    GapClass::ProgramClean
                } else {
                    GapClass::FnCleanProgramRejected
                };
                out.push((j, k, class));
            }
        }
        out
    }

    /// The count of bodies in each class, in the order of [`GapClass::ALL`].
    pub fn class_counts(&self, c: &Checked) -> [usize; 4] {
        let mut n = [0; 4];
        for (_, _, class) in self.classes(c) {
            if let Some(slot) = GapClass::ALL
                .iter()
                .position(|&g| g == class)
                .and_then(|p| n.get_mut(p))
            {
                *slot += 1;
            }
        }
        n
    }

    /// The bodies where the checker and a proof disagree: the function name,
    /// the body index, the certificate and the reason.
    pub fn disagreements(&self) -> Vec<(&str, usize, Cert, &str)> {
        let mut out = Vec::new();
        for f in &self.functions {
            for (k, b) in f.bodies.iter().enumerate() {
                for (c, u) in b.unproved() {
                    if let Unproved::Disagreement(r) = u {
                        out.push((f.name.as_str(), k, c, r.as_str()));
                    }
                }
            }
        }
        out
    }

    /// The count of bodies with no proof for each certificate and reason,
    /// the most frequent first (then in the order of the text).
    pub fn reasons(&self) -> Vec<(String, usize)> {
        let mut m: BTreeMap<String, usize> = BTreeMap::new();
        for b in self.functions.iter().flat_map(|f| &f.bodies) {
            for (c, u) in b.unproved() {
                *m.entry(format!("{} {}: {}", c.name(), u.kind(), u.reason()))
                    .or_default() += 1;
            }
        }
        let mut v: Vec<(String, usize)> = m.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        v
    }
}

/// The span of the entry node of `f`.
fn entry_span(f: &FnFacts) -> Span {
    f.nodes.first().map_or(Span { lo: 0, hi: 0 }, |n| n.span)
}

/// The proof of function `i` with `bodies`.
fn fn_proof(c: &Checked, i: usize, bodies: Vec<BodyProof>) -> FnProof {
    let b = &c.analysis.bodies[i];
    FnProof {
        index: i,
        name: b.facts.name.clone(),
        unit: b.unit,
        span: entry_span(&b.facts),
        bodies,
    }
}

/// The proof of a function with `n` bodies and one status for all of them.
fn whole(c: &Checked, i: usize, n: usize, why: Unproved) -> FnProof {
    fn_proof(c, i, vec![BodyProof::both(&Err(why)); n.max(1)])
}

/// Builds the proof certificates of each function of `c`.
///
/// A program that the `ir` pipeline refuses (W0708) has no checked
/// function, so its coverage is empty. A program with a construct that
/// the facts do not model (stage R0g) gets the proofs of the components
/// that the construct does not touch
/// ([`weft_sema::factgen::components_split`]). It runs on a large stack
/// ([`weft_sema::on_large_stack`]), as the check does.
pub fn coverage(c: &Checked) -> Coverage {
    weft_sema::on_large_stack(|| coverage_here(c))
}

/// [`coverage`] on the current stack.
fn coverage_here(c: &Checked) -> Coverage {
    let n = c.analysis.bodies.len();
    if c.refused() || c.reports.len() != n {
        return Coverage::default();
    }
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let mut out: Vec<Option<FnProof>> = vec![None; n];
    // The proof of the function of component `comp` of program `prog`.
    let put = |out: &mut Vec<Option<FnProof>>,
               prog: &weft_sema::irbuild::Built,
               comp: &weft_sema::factgen::Component| {
        let i = comp.index;
        let (Some(b), Some(r)) = (c.analysis.bodies.get(i), c.reports.get(i)) else {
            return;
        };
        if let Some(slot) = out.get_mut(i) {
            *slot = Some(one(c, i, &b.facts, r, prog, comp));
        }
    };
    // The constructs with no full facts can be in some components only:
    // the other components have full facts.
    let split = comps
        .is_err()
        .then(|| weft_sema::factgen::components_split(&c.analysis))
        .flatten();
    match (comps, split) {
        (Ok(comps), _) => {
            for comp in &comps {
                put(&mut out, &prog, comp);
            }
        }
        (Err(_), Some(split)) => {
            for comp in &split.components {
                let Some(why) = split.outside.get(&comp.index) else {
                    put(&mut out, &split.built, comp);
                    continue;
                };
                let n = 1 + comp.emitted.closure_entries.len() + comp.emitted.clause_entries.len();
                if let Some(slot) = out.get_mut(comp.index) {
                    *slot = Some(whole(c, comp.index, n, Unproved::Outside(why.clone())));
                }
            }
        }
        (Err(u), None) => {
            let why = format!("the IR has no components: {}", u.reason);
            for (i, slot) in out.iter_mut().enumerate() {
                *slot = Some(whole(c, i, 1, Unproved::Outside(why.clone())));
            }
        }
    }
    let functions = out
        .into_iter()
        .enumerate()
        .map(|(i, p)| {
            p.unwrap_or_else(|| {
                whole(
                    c,
                    i,
                    1,
                    Unproved::Outside("the function has no IR component".into()),
                )
            })
        })
        .collect();
    Coverage { functions }
}

/// The nodes where the checker finds an error that the effects certificate
/// proves absent: W0601 (`unconsumed`, `overwritten`), W0602
/// (`abort_unhandled`), W0302, W0501 and W0502 (`use_after_move`) and W0503
/// (`live_across_multi`).
fn effects_errors(v: &Violations) -> BTreeSet<NodeId> {
    v.unconsumed
        .iter()
        .chain(&v.overwritten)
        .chain(&v.abort_unhandled)
        .chain(&v.use_after_move)
        .chain(&v.live_across_multi)
        .map(|&(_, p)| p)
        .collect()
}

/// `v` if it has `n` statuses, else `n` statuses outside the proof.
fn fit(v: Vec<Status>, n: usize) -> Vec<Status> {
    if v.len() == n {
        v
    } else {
        vec![
            Err(Unproved::Outside(
                "the glue gives a different count of bodies".into()
            ));
            n
        ]
    }
}

/// The proof of one function: component `comp`, checked as body `i` with
/// the facts `facts` and the report `r`.
fn one(
    c: &Checked,
    i: usize,
    facts: &FnFacts,
    r: &Report,
    prog: &weft_sema::irbuild::Built,
    comp: &weft_sema::factgen::Component,
) -> FnProof {
    // The bodies of the component: the entry body, the closure bodies and
    // the clause bodies (the islands of the glue).
    let e = &comp.emitted;
    let n = 1 + e.closure_entries.len() + e.clause_entries.len();
    // The mirrors read the facts of the component, before the prune step of
    // stage C1.4 (`weft_sema::factgen::prune`): the IR tables name their
    // nodes. The checker saw the pruned facts. So the pruned facts of the
    // component must be the facts that the checker saw, else the proof is
    // of other facts.
    let mut pruned = comp.facts.clone();
    weft_sema::factgen::prune::prune(&mut pruned);
    if pruned != *facts {
        return whole(
            c,
            i,
            n,
            Unproved::Outside("the checker saw other facts than those of the IR".into()),
        );
    }
    // The verdict of the checker on the facts that the mirrors read.
    let full = match try_check(&comp.facts) {
        Ok(full) => full,
        Err(e) => return whole(c, i, n, Unproved::Outside(e.to_string())),
    };
    let borrowing = fit(borrowing(&prog.program, comp, facts, &full, r, n), n);
    let effects = match strict_abort(comp, facts) {
        // A failure on the stricter facts is outside the proof (the checker
        // saw the value with `on abort`), unless the checker rejects the
        // body with an effects error at a node of it (`full` and `r` are the
        // reports on the facts that the checker saw).
        Some((sc, sf)) => effects(prog, &sc, &sf, &full, r, &c.diags, n)
            .into_iter()
            .map(|s| match s {
                Err(Unproved::Outside(_) | Unproved::Disagreement(_)) => {
                    Err(Unproved::Outside(EFF_GENERIC_ABORT.into()))
                }
                s => s,
            })
            .collect(),
        None => effects(prog, comp, facts, &full, r, &c.diags, n),
    };
    let effects = fit(effects, n);
    let bodies = borrowing
        .into_iter()
        .zip(effects)
        .map(|(borrowing, effects)| BodyProof { borrowing, effects })
        .collect();
    fn_proof(c, i, bodies)
}

/// The component `comp` and the pruned facts `pruned` with no `on abort`
/// for each linear value whose `on abort` comes from a type argument (a
/// `Task<T>` handle of a generic body). `None` if there is no such value.
///
/// A type argument with no `on abort` gives the value no `on abort`. The
/// rules of the spec read `has_on_abort` only in a negation, so the facts
/// without the flag have each error of the facts with it. The effects proof
/// on these facts thus holds for each type argument.
fn strict_abort(
    comp: &weft_sema::factgen::Component,
    pruned: &FnFacts,
) -> Option<(weft_sema::factgen::Component, FnFacts)> {
    let generic = |i: &weft_facts::VarInfo| {
        i.flags.linear
            && i.flags.has_on_abort
            && i.generic.linear.is_empty()
            && !i.generic.on_abort.is_empty()
    };
    if !comp.facts.vars.iter().any(generic) {
        return None;
    }
    let clear = |f: &mut FnFacts| {
        for i in &mut f.vars {
            if generic(i) {
                i.flags.has_on_abort = false;
            }
        }
    };
    let mut c = comp.clone();
    clear(&mut c.facts);
    let mut p = pruned.clone();
    clear(&mut p);
    Some((c, p))
}

/// The borrowing certificate of each body of component `comp`. `pruned`
/// is the facts after the prune step, `full` is the report of the checker
/// on the facts of the component, and `r` the report on the pruned facts.
///
/// The verified `weft_verified::cert::borrowing_cert` runs each check. This
/// function gives it the inputs (the rows, the gen sets of the checker, the
/// mirrors, the maps and the stores of the IR) and gives each verdict a
/// status. A body is proved only if its verdict is `Proved`
/// (`cert_link::thm_cert_borrowing_body` of `proofs/link`).
fn borrowing(
    prog: &weft_ir::Program,
    comp: &weft_sema::factgen::Component,
    pruned: &FnFacts,
    full: &Report,
    r: &Report,
    n: usize,
) -> Vec<Status> {
    let all = |u: Unproved| vec![Err(u); n];
    // The gen sets of the checker on the facts that the mirror reads. The
    // prune step keeps the W0301 verdict: a different verdict is a
    // disagreement (a bug of the prune step).
    let gen = match invalidated_at(&comp.facts) {
        Ok(g) => g,
        Err(e) => return all(Unproved::Outside(e.to_string())),
    };
    let gen_after = match invalidated_at(pruned) {
        Ok(g) => g,
        Err(e) => return all(Unproved::Outside(e.to_string())),
    };
    if full.violations.error.is_empty() != r.violations.error.is_empty() {
        return all(Unproved::Disagreement(
            "the W0301 verdict of the checker differs before and after the prune step".into(),
        ));
    }
    let ms = match weft_sema::factgen::embed::mirrors(prog, comp, &gen) {
        Ok(ms) => ms,
        Err(why) => return all(Unproved::Outside(why.into())),
    };
    let rejected = !r.violations.error.is_empty();
    // The map of each body: a witness, which the verified check
    // `ir_refine::refines` validates.
    let Some(graph) = fact_graph(&comp.facts, &gen) else {
        return all(Unproved::Outside(ROWS_FAIL.into()));
    };
    let Some(maps) = ms
        .iter()
        .map(|one| weft_sema::factgen::embed::refinement(&graph, one))
        .collect::<Option<Vec<_>>>()
    else {
        return all(Unproved::Outside(MAP_FAILS.into()));
    };
    // The inputs of each body, and the reason of a body with no mirror.
    let mut outside: Vec<Option<&'static str>> = Vec::with_capacity(ms.len());
    let mut bodies = Vec::with_capacity(ms.len());
    for one in ms {
        let stores = ir_stores_of(prog, comp, &one);
        let (mirror, why) = match one.mirror {
            Ok(m) => (Some(m), None),
            Err(why) => (None, Some(why)),
        };
        outside.push(why);
        bodies.push(BorrowBody {
            mirror,
            rc: one.rc,
            pairs: one.pairs,
            vars: one.home_vars,
            stores,
        });
    }
    let pairs = |g: &BTreeSet<(VarId, NodeId)>| -> Vec<(usize, usize)> {
        g.iter().map(|&(v, n)| (v.index(), n.index())).collect()
    };
    let cert = match borrowing_cert(
        &comp.facts.rows(),
        &pairs(&gen),
        &pruned.rows(),
        &pairs(&gen_after),
        &bodies,
        &maps,
    ) {
        Ok(cert) => cert,
        Err(BorrowFail::Rows) => return all(Unproved::Outside(ROWS_FAIL.into())),
        Err(BorrowFail::Maps) => return all(Unproved::Outside(MAP_FAILS.into())),
        Err(BorrowFail::Gens) => return all(Unproved::Outside(GENS_FAIL.into())),
        Err(BorrowFail::Prune) => return all(Unproved::Disagreement(PRUNE_W0301.into())),
    };
    cert.verdicts
        .into_iter()
        .zip(outside)
        .map(|(v, why)| {
            let text = match v {
                BorrowVerdict::Proved => return Ok(()),
                BorrowVerdict::NoMirror => {
                    return Err(Unproved::Outside(
                        why.unwrap_or("the body has no mirror").into(),
                    ))
                }
                BorrowVerdict::Embed(errs) => format!("the embedding check fails: {errs:?}"),
                BorrowVerdict::Accepts => {
                    "the facts of the mirror have a use of an invalid reference".to_string()
                }
                // B1rc: a borrow through an `Rc` handle needs the
                // conditions of `ir_rc::rc_ok` (theorem `thm_ir_rc_no_ub`).
                BorrowVerdict::Rc => return Err(Unproved::Outside(RC_FAILS.into())),
                // B1rc has no move of a handle, except at a call that can
                // take the object away (`ir_rc::rc_moves_ok`).
                BorrowVerdict::RcMoved => return Err(Unproved::Outside(RC_MOVED.into())),
                // Translation validation: the mirror must say at least what
                // the facts of the checker say (`ir_refine::refines`).
                BorrowVerdict::Refine => return Err(Unproved::Outside(REFINE_FAILS.into())),
                // The home of each variable of the facts is the root of its
                // owner in the facts (`ir_held::homes_owned`, theorem
                // `thm_glue_w0301_owned`). Else a wrong root of a local can
                // move the homes and the stores in the same way.
                BorrowVerdict::Owners => return Err(Unproved::Outside(OWNERS_FAIL.into())),
                // The pairs of the glue must give one home to each mirror
                // variable (`ir_held::mirror_homes`).
                BorrowVerdict::Homes => return Err(Unproved::Outside(HOMES_FAIL.into())),
                // The held reference of each load must be the value of the
                // last store into the slot on each path to the load
                // (`ir_held::held_ok`).
                BorrowVerdict::Held => return Err(Unproved::Outside(HELD_FAILS.into())),
                // The cell of a root that a load reads changes only at a
                // store of the IR that the mirror explains
                // (`ir_stores::stores_ok`).
                BorrowVerdict::Stores => return Err(Unproved::Outside(STORES_FAILS.into())),
                // A store through a reference can write each root that the
                // facts change at its node (`ir_stores::via_ok`).
                BorrowVerdict::Via => return Err(Unproved::Outside(VIA_FAILS.into())),
                BorrowVerdict::Rest => return Err(Unproved::Outside(REST_FAILS.into())),
            };
            Err(if rejected {
                Unproved::Rejected(text)
            } else {
                Unproved::Disagreement(text)
            })
        })
        .collect()
}

/// The stores of the IR at the nodes of mirror `one` of component `comp`,
/// as the verified check `ir_stores::stores_ok` reads them
/// (`weft_sema::factgen::stores`).
fn ir_stores_of(
    prog: &weft_ir::Program,
    comp: &weft_sema::factgen::Component,
    one: &weft_sema::factgen::embed::Mirrored,
) -> Vec<weft_verified::ir_stores::IrStore> {
    let stores = weft_sema::factgen::stores::ir_stores(prog, comp, &one.keys);
    weft_sema::factgen::stores::to_verified(prog, comp, one, &stores)
}

/// The effects certificate of each body of component `comp`. `pruned` is
/// the facts after the prune step, `full` is the report of the checker on
/// the facts of the component, and `r` the report on the pruned facts.
///
/// The verified `weft_verified::cert::effects_cert` runs each check. This
/// function gives it the inputs (the rows, the mirrors and the maps) and
/// gives each verdict a status. A body is proved only if its verdict is
/// `Proved` (`cert_link::thm_cert_effects_body` of `proofs/link`).
///
/// A body whose mirror fails the check is "rejected" only if the checker
/// finds an effects error at a node of the body, and also on the pruned
/// facts. Else the checker and the proof disagree.
fn effects(
    prog: &weft_sema::irbuild::Built,
    comp: &weft_sema::factgen::Component,
    pruned: &FnFacts,
    full: &Report,
    r: &Report,
    diags: &[Diagnostic],
    n: usize,
) -> Vec<Status> {
    let all = |u: Unproved| vec![Err(u); n];
    let ms = match weft_sema::factgen::eff_embed::eff_mirrors(&prog.program, &prog.tys, comp) {
        Ok(ms) => ms,
        Err(why) => return all(Unproved::Outside(why.into())),
    };
    let bad = effects_errors(&full.violations);
    let rejects = !effects_errors(&r.violations).is_empty();
    // The map of each body with a mirror (a witness, which the verified
    // check `eff_refine::eff_refines` validates), and the inputs of each
    // body. `fail` is true for the block of a clause of `fail`.
    let mut maps = Vec::new();
    let mut bodies = Vec::with_capacity(ms.len());
    let mut notes: Vec<(Option<&'static str>, bool, bool)> = Vec::with_capacity(ms.len());
    for m in ms {
        let map = m.mirror.as_ref().ok().and_then(|mirror| {
            weft_sema::factgen::eff_embed::eff_refinement(&comp.facts, &m.nodes, mirror)
        });
        let map = map.map(|x| {
            maps.push(x);
            maps.len() - 1
        });
        let here = m.nodes.iter().any(|p| bad.contains(p));
        let (prog_of, why, fail) = match m.mirror {
            Ok(mirror) => {
                // W0504 is an error of the type pass: the check rejects a
                // clause of `fail` that resumes, and the type pass rejects
                // it too.
                let fail = mirror
                    .prog
                    .blocks
                    .get(mirror.block)
                    .is_some_and(|b| b.sig.kmode == Some(weft_verified::eff_embed::OpMode::Fail))
                    && weft_sema::factgen::eff_embed::w0504_rejects(&prog.program, m.body, diags);
                (Some(mirror.prog), None, fail)
            }
            Err(why) => (None, Some(why), false),
        };
        notes.push((why, here, fail));
        bodies.push(EffBody {
            prog: prog_of,
            map,
            nodes: m.nodes.iter().map(|p| p.index()).collect(),
        });
    }
    let cert = match effects_cert(&comp.facts.rows(), &pruned.rows(), &bodies, &maps) {
        Ok(cert) => cert,
        Err(EffFail::Rows) => return all(Unproved::Outside(ROWS_FAIL.into())),
        // The verified checks require `spec_flow_wf`.
        Err(EffFail::FlowWf) => return all(Unproved::Outside(FLOW_WF_FAILS.into())),
        Err(EffFail::Maps) => return all(Unproved::Outside(MAP_FAILS.into())),
        // The facts mirror after the prune step must have the same errors
        // of the spec, for the same variables (`glue::eff_same_verdict`).
        Err(EffFail::Prune) => return all(Unproved::Disagreement(PRUNE_EFFECTS.into())),
    };
    cert.verdicts
        .into_iter()
        .zip(notes)
        .map(|(v, (why, here, fail))| {
            let e = match v {
                EffVerdict::Proved => return Ok(()),
                EffVerdict::NoMirror => {
                    return Err(Unproved::Outside(
                        why.unwrap_or("the body has no effects mirror").into(),
                    ))
                }
                // Translation validation: the mirror must hold the linear
                // values and the continuation state of the facts of the
                // checker (`eff_refine::eff_refines`).
                EffVerdict::Refine => return Err(Unproved::Outside(EFF_REFINE_FAILS.into())),
                EffVerdict::Rest => return Err(Unproved::Outside(EFF_REST_FAILS.into())),
                // W0302, W0502 and W0503 on the facts at the nodes of the
                // body, for the pairs that the model does not decide
                // (`eff_moves_rest`). The checker computes them with the
                // same verified analyses, so a failure is an error of the
                // checker here.
                EffVerdict::Moves => {
                    let text = EFF_MOVES_FAILS.to_string();
                    return Err(if here && rejects {
                        Unproved::Rejected(text)
                    } else {
                        Unproved::Disagreement(text)
                    });
                }
                EffVerdict::Check(e) => e,
            };
            let text = match e {
                EffError::Main => "the effects check fails: the main block of the mirror",
                EffError::Block { .. } => "the effects check fails: a rule of the block",
                EffError::Node { .. } => "the effects check fails: a rule of a node",
            }
            .to_string();
            Err(if (here && rejects) || fail {
                Unproved::Rejected(text)
            } else {
                Unproved::Disagreement(text)
            })
        })
        .collect()
}

/// The W0709 errors of `--require-proof`.
///
/// One error for each function with a body that has no proof of a
/// certificate ([`FnProof::first_unproved`]). A body that the checker
/// rejects with an error of the certificate, and whose mirror fails for
/// that reason, needs no W0709: the error of the checker already rejects
/// it.
pub fn refusals(cov: &Coverage) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for f in &cov.functions {
        let Some((k, cert, u)) = f.first_unproved() else {
            continue;
        };
        let part = if k == 0 {
            "its body".to_string()
        } else {
            format!("its body {k} (a closure or a clause)")
        };
        let proof = match cert {
            Cert::Borrowing => "the proof",
            Cert::Effects => "the effects proof",
        };
        let msg = match u {
            Unproved::Rejected(_) => continue,
            Unproved::Disagreement(r) => format!(
                "`{}` has no proof of {}: the checker accepts {part}, but {proof} rejects it ({r}). This is a bug of the checker or of the glue",
                f.name,
                cert.rules()
            ),
            Unproved::Outside(r) => format!(
                "`{}` has no proof of {}: {part} is outside {proof} ({r})",
                f.name,
                cert.rules()
            ),
        };
        let mut d = Diagnostic::error(Code::W0709, msg, f.span);
        d.unit = f.unit;
        out.push(d);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(name: &str, bodies: Vec<(Status, Status)>) -> FnProof {
        FnProof {
            index: 0,
            name: name.into(),
            unit: 1,
            span: Span { lo: 3, hi: 4 },
            bodies: bodies
                .into_iter()
                .map(|(borrowing, effects)| BodyProof { borrowing, effects })
                .collect(),
        }
    }

    fn out(r: &str) -> Status {
        Err(Unproved::Outside(r.into()))
    }

    /// A disagreement is a W0709 error of its own text, before a body
    /// outside the proof. A function that the checker rejects gets none.
    #[test]
    fn a_disagreement_gets_a_w0709_that_names_a_bug() {
        let cov = Coverage {
            functions: vec![
                f(
                    "a",
                    vec![
                        (out("x"), Ok(())),
                        (Err(Unproved::Disagreement("y".into())), Ok(())),
                    ],
                ),
                f(
                    "b",
                    vec![
                        (Ok(()), Ok(())),
                        (Err(Unproved::Rejected("z".into())), Ok(())),
                    ],
                ),
                f("c", vec![(Ok(()), Ok(()))]),
            ],
        };
        assert_eq!(cov.bodies(), (2, 5));
        assert_eq!(cov.bodies_by(Cert::Borrowing), (2, 5));
        assert_eq!(cov.bodies_by(Cert::Effects), (5, 5));
        assert_eq!(cov.functions(), (1, 3));
        assert_eq!(cov.disagreements(), vec![("a", 1, Cert::Borrowing, "y")]);
        let ds = refusals(&cov);
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!(ds[0].code, Code::W0709);
        assert_eq!(ds[0].unit, 1);
        assert!(
            ds[0]
                .message
                .contains("body 1 (a closure or a clause), but the proof rejects it (y)")
                && ds[0]
                    .message
                    .contains("a bug of the checker or of the glue"),
            "{}",
            ds[0].message
        );
        assert_eq!(
            cov.reasons(),
            vec![
                ("borrowing disagreement: y".to_string(), 1),
                ("borrowing outside: x".to_string(), 1),
                ("borrowing rejected: z".to_string(), 1)
            ]
        );
    }

    /// A body is proved only when the two certificates hold. A body outside
    /// the effects proof gets a W0709 that names the effects rules. An
    /// effects disagreement comes before a borrowing body outside the proof.
    #[test]
    fn a_body_needs_both_certificates() {
        let cov = Coverage {
            functions: vec![
                f("a", vec![(Ok(()), out("e"))]),
                f(
                    "b",
                    vec![
                        (out("x"), Ok(())),
                        (Ok(()), Err(Unproved::Disagreement("d".into()))),
                    ],
                ),
                f("c", vec![(Ok(()), Err(Unproved::Rejected("r".into())))]),
            ],
        };
        assert_eq!(cov.bodies(), (0, 4));
        assert_eq!(cov.bodies_by(Cert::Borrowing), (3, 4));
        assert_eq!(cov.bodies_by(Cert::Effects), (1, 4));
        assert_eq!(cov.functions(), (0, 3));
        assert_eq!(cov.disagreements(), vec![("b", 1, Cert::Effects, "d")]);
        let ds = refusals(&cov);
        assert_eq!(ds.len(), 2, "{ds:?}");
        assert_eq!(
            ds[0].message,
            "`a` has no proof of the effects rules (W0302, W0501, W0502, W0503, W0601, W0602): its body is outside the effects proof (e)"
        );
        assert!(
            ds[1].message.starts_with(
                "`b` has no proof of the effects rules (W0302, W0501, W0502, W0503, W0601, W0602): the checker accepts its body 1 (a closure or a clause), but the effects proof rejects it (d)"
            ),
            "{}",
            ds[1].message
        );
    }
}
