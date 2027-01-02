//! The fact generator of the `ir` pipeline (`docs/ir.md` section 6).
//!
//! The fact generator reads the IR of a program and writes one [`FnFacts`]
//! for each function and each test, with the schema of `weft-facts`. During
//! the migration it runs next to the old lowering (plan §2.6, stage F1):
//!
//! - `run` builds the IR of the analysis, finds the construct groups of each
//!   body (`crate::irbuild::scope`) and decides the scope of the program. A
//!   program is in scope when each group that it uses is on
//!   ([`crate::Options::ir_groups`]) and the fact generator supports each one.
//!   Else the old pipeline checks the whole program, and [`Scope::fallback`]
//!   says why.
//! - For a program in scope, [`emit`] writes the facts. It starts from the
//!   facts of the declarations of each body (the name, the effect names, the
//!   flags of the driver). The `ir` pipeline then keeps the diagnostics of
//!   `typeck` (`docs/ir.md` 2.4) and of the builder.
//!
//! Stage F4: [`emit`] writes the facts of the bodies with no call, no
//! `perform` and no `resume` (group A with no calls): the analysis
//! (`crate::analysis`) gives the states, and the templates ([`templates`])
//! write the facts of each node. Stage F5 adds the calls of the functions
//! whose summary comes from a signature ([`summaries`]), and the W0204 store
//! check ([`Input::diags`]). Stage F6 adds the summaries of the bodies: the
//! fixpoint of the call graph (`crate::analysis::callgraph`) runs the fact
//! generator on each function body, callees first, and [`emit`] keeps the
//! facts of its last round. It also adds a `perform` through the capability
//! of a caller (`crate::analysis::unknown`), and W0701 and W0706 from the
//! inferred signatures. Stage F7 adds the abort destinations of each node
//! ([`frames`]: no abort edge for a call that cannot abort, `assert` in the
//! summaries), the `on abort` function at an `UnwindValue`, and W0118 as a
//! query over the summaries ([`checks`]). Stage F11 adds the closures: each
//! closure body is a component of the facts of its function, with a summary
//! in the terms of its interface for the calls of the closure and facts that
//! are instantiated with the places of the maker (`docs/ir.md` 6.5, 6.7).
//! Stage F14 adds the handlers ([`handlers`]): the handled body splices into
//! the component of its site, each clause body is a component of the facts
//! of its function, and the code of a clause before and after its resume
//! points goes to the nodes that run it. A program with another construct
//! gets
//! [`Unsupported`]: the old pipeline checks it. A test can give another emit
//! ([`crate::analyze_with_emit`]), and [`preview`] gives the facts of one
//! body.

pub mod alpha;
pub mod checks;
pub mod code_frame;
pub mod decls;
pub mod eff_embed;
pub mod embed;
mod flows;
pub mod frame;
pub mod frames;
pub mod generic;
pub mod gret;
pub mod handlers;
pub mod holders;
pub mod instantiate;
mod kept;
pub mod kernel;
pub mod late;
pub mod nodes;
pub mod prune;
pub mod rels;
pub mod seeds;
pub mod stores;
pub mod templates;
mod unset;
pub mod vars;

use std::fmt;

use weft_facts::{FnFacts, PlaceId};
use weft_syntax::diag::Diagnostic;

use crate::analysis::summary::Clash;
use crate::irbuild::scope::{self, Group, Groups};
use crate::irbuild::{self, Built, Outcome};
use crate::{Analysis, BodyFacts};

/// The fact generator does not support a group that the program uses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported {
    /// The group.
    pub group: Group,
    /// Why, for the note of the fallback.
    pub reason: String,
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the fact generator does not support group {}: {}",
            self.group, self.reason
        )
    }
}

/// What [`emit`] reads.
#[derive(Clone, Copy, Debug)]
pub struct Input<'a> {
    /// The analysis: the program, the declarations of the bodies and the
    /// THIR tables. The fact generator does not read the facts and the
    /// signatures of the old lowering and of its inference (plan stage R0i).
    pub analysis: &'a Analysis,
    /// The IR.
    pub built: &'a Built,
    /// The scope of the program.
    pub scope: &'a Scope,
    /// The diagnostics of the fact generator: the W0204 store check
    /// (`docs/ir.md` 6.9), W0701 and W0706 of the effect inference
    /// (`docs/ir.md` 6.8).
    pub diags: &'a std::cell::RefCell<Vec<Diagnostic>>,
    /// The `EffectSig` of each function whose summary comes from its body
    /// (`crate::analysis::sig::to_effect_sig`).
    pub effects: &'a std::cell::RefCell<Vec<(crate::FnId, crate::program::EffectSig)>>,
    /// No root handler serves an effect (W0118).
    pub no_runtime: bool,
    /// W0118 from the summaries of the `on abort` functions
    /// ([`checks::on_abort_rows`]). For an emit that leaves it `None`,
    /// `factgen::run` asks the summaries itself.
    pub on_abort: &'a std::cell::RefCell<Option<Vec<Diagnostic>>>,
}

/// A fact generator.
///
/// It writes the facts of each body of the analysis into `facts`, one
/// [`FnFacts`] for each body, in the order of [`Analysis::bodies`]. Each one
/// has the facts of the declarations already.
pub type Emit = fn(&Input<'_>, &mut [FnFacts]) -> Result<(), Unsupported>;

/// The fact generator of the `ir` pipeline.
///
/// It writes the facts of each body with IR into the entry of the body in
/// `facts` ([`emit_body`]). A body with no IR keeps the facts of its
/// declarations.
///
/// # Errors
///
/// Returns [`Unsupported`] for the first body with a construct that the
/// fact generator does not support yet.
pub fn emit(input: &Input<'_>, facts: &mut [FnFacts]) -> Result<(), Unsupported> {
    match emit_each(input, facts, true).failed.into_iter().next() {
        Some((_, u)) => Err(u),
        None => Ok(()),
    }
}

/// What [`emit_each`] gives next to the facts.
#[derive(Clone, Debug, Default)]
pub struct EachOut {
    /// Each body that the fact generator does not support, by its index in
    /// [`Analysis::bodies`], with the reason. The order is the order of the
    /// bodies.
    pub failed: Vec<(usize, Unsupported)>,
    /// The diagnostics of the fact generation of each body that it
    /// supports, by the index of the body (the W0204 store check).
    pub body_diags: Vec<(usize, Vec<Diagnostic>)>,
    /// The errors of the rules of plan stage R0z (Z1) that the analysis of
    /// a body of [`EachOut::failed`] found before it stopped, by the index
    /// of the body.
    pub later: Vec<(usize, Vec<Diagnostic>)>,
    /// The errors of the rules of Z1 of each body that the fact generator
    /// supports, by the index of the body. They are not in the diagnostics:
    /// [`IrFacts::z1`] holds them.
    pub body_z1: Vec<(usize, Vec<Diagnostic>)>,
}

/// The fact generator [`emit`], with a choice to go on after a body that it
/// does not support.
///
/// It does not stop at the first body that
/// it does not support if `first` is false (plan stage R0z, Z0 and rule G).
/// A body that it does not support gets the worst case of its declaration
/// for its callers (stage R0b), so the facts of a body that does not reach
/// it hold. With `first`, it stops at the first such body, as [`emit`].
pub fn emit_each(input: &Input<'_>, facts: &mut [FnFacts], first: bool) -> EachOut {
    let mut out = EachOut::default();
    let _ = crate::analysis::clause::take_pending_escapes();
    let _ = crate::analysis::clause::take_kept();
    let rows = frames::ClauseDynRows::enter();
    let dests = frames::ValueDests::enter();
    let mut inf = infer_rows(input.analysis, input.built, &rows, &dests);
    // The summary check (gap 3 of `docs/ir.md` 9.8): a published summary
    // that does not cover a change of its body. The facts of a caller can
    // miss that change, so the program is not in scope on these facts: the
    // check of the facts decides (`Scope::pending`). A program with an
    // error stays rejected, else the checker refuses it (W0708).
    for (_, why) in &inf.summary_gaps {
        crate::analysis::clause::note_pending(Unsupported {
            group: Group::A,
            reason: why.clone(),
        });
    }
    // The run nodes of rule D, form 3 (plan stage R0z Q01) of the bodies
    // that the fact generator supports, from their last emit.
    let mut kept: Vec<crate::analysis::clause::KeptNode> = Vec::new();
    for (i, e) in input.built.entries.iter().enumerate() {
        let Outcome::Built(entry) = e.outcome else {
            continue;
        };
        let Some(f) = facts.get_mut(i) else {
            continue;
        };
        let ds = match inf.facts.remove(&i) {
            Some(Ok((done, ds))) => {
                *f = done;
                let z1 = inf.z1.remove(&i).unwrap_or_default();
                crate::analysis::clause::sink_z1(z1.clone());
                out.body_z1.push((i, z1));
                kept.extend(inf.kept.remove(&i).unwrap_or_default());
                ds
            }
            Some(Err(u)) => {
                out.failed.push((i, u));
                out.later
                    .push((i, inf.later.remove(&i).unwrap_or_default()));
                if first {
                    return out;
                }
                continue;
            }
            None => {
                let _ = crate::analysis::clause::take_errors();
                let r = emit_body(input.analysis, input.built, &inf.sums, i, entry, f);
                let errors = crate::analysis::clause::take_errors();
                let nodes = crate::analysis::clause::take_kept();
                match r {
                    Ok(ds) => {
                        kept.extend(nodes);
                        crate::analysis::clause::sink_z1(errors.clone());
                        out.body_z1.push((i, errors));
                        ds
                    }
                    Err(u) => {
                        out.failed.push((i, u));
                        out.later.push((i, errors));
                        if first {
                            return out;
                        }
                        continue;
                    }
                }
            }
        };
        out.body_diags.push((i, ds.clone()));
        input.diags.borrow_mut().extend(ds);
    }
    // A body that the inference did not emit, whose function values reach a
    // local handler that its facts do not have (plan stage R0z O97B,
    // R-VDEST).
    if !frames::take_value_found().is_empty() {
        crate::analysis::clause::note_pending(Unsupported {
            group: Group::C,
            reason: VALUE_DEST_MISS.to_string(),
        });
    }
    // A closure that runs outside the handler of its capability (stage
    // R0g): W0313 for that handler must reject the program, else the old
    // pipeline checks it.
    let pending = crate::analysis::clause::take_pending_escapes();
    if !pending.is_empty() {
        // Rule D, form 3 (plan stage R0z Q01): W0313 for a run outside a
        // handler that no diagnostic reports, where a clause keeps the
        // closure across its `resume`.
        kept::report(input, &kept, &pending);
        // A run outside a handler whose W0313 (or W0314) the fact
        // generator does not give: the check decides.
        let diags = input.diags.borrow();
        if !pending
            .into_iter()
            .all(|e| escape_reported(&input.built.program, &diags, e))
        {
            crate::analysis::clause::note_pending(Unsupported {
                group: Group::D,
                reason: CAP_LEAVES.to_string(),
            });
        }
    }
    *input.on_abort.borrow_mut() = Some(checks::on_abort_rows(
        input.analysis,
        input.built,
        &inf.sums,
        input.no_runtime,
    ));
    let mut diags = input.diags.borrow_mut();
    diags.extend(inf.diags);
    for (f, e) in &inf.effects {
        diags.extend(w0701(input.analysis, *f, e));
    }
    input.effects.borrow_mut().extend(inf.effects);
    out
}

/// True if the diagnostics `diags` report the run outside a handler `e` of
/// `crate::analysis::clause::note_pending_escape` (stage R0g): a W0313 at
/// the `handle` of the handler, or a W0314 for a run in a task.
fn escape_reported(
    p: &weft_ir::Program,
    diags: &[Diagnostic],
    (h, task): (weft_ir::HandlerId, bool),
) -> bool {
    (task
        && diags
            .iter()
            .any(|d| d.code == weft_syntax::diag::Code::W0314))
        || checks::handle_span(p, h).is_some_and(|sp| {
            diags.iter().any(|d| {
                d.code == weft_syntax::diag::Code::W0313
                    && d.unit == sp.unit as usize
                    && d.span.lo == sp.lo
                    && d.span.hi == sp.hi
            })
        })
}

/// The most runs of the analysis of a program in [`infer_rows`].
const DYN_ROW_RUNS: usize = 4;

/// The most runs of the analysis of a program in [`infer_rows`] that add
/// destinations of function values (plan stage R0z O97B, part 2).
///
/// Each run adds destinations only, and a program has a finite set of
/// them, so the runs stop. One run can find a destination that only the
/// destinations of the run before show (a clause that moves function
/// values from local to local: a chain of N locals needs N + 1 runs). The
/// bound is a limit of the resources: a longer chain gets R-VDEST.
const VALUE_DEST_RUNS: usize = 32;

/// The reason of the refusal R-VDEST (plan stage R0z O97B, part 2).
///
/// A program whose function values reach a local handler that the last
/// run of the analysis did not have as a destination stays out of scope,
/// unless the facts reject it.
pub const VALUE_DEST_MISS: &str =
    "a function value that a callee runs reaches a local handler that the facts do not have as a destination of the run node (plan stage R0z O97B, R-VDEST)";

/// The fixpoint of the summaries (`crate::analysis::callgraph::infer`), with
/// the run nodes of clauses that can resume more than once (plan stage R0z
/// Z7).
///
/// The analysis finds such a node (`clause::Handlers::dyn_rows`) only after
/// the facts of the nodes that run the clause have their re-entry edges
/// (stage R0k-c2), so the node is pending (`analysis::static_row`). Then
/// the analysis of the program runs again with the node as a row of its
/// clause ([`frames::ClauseDynRows`]): the nodes that run the clause get
/// the re-entry, and the re-entry edges of the clause come from the
/// `Return`s of the function, as for a row that the facts know before the
/// analysis. Each run adds rows only, so the runs stop. After
/// [`DYN_ROW_RUNS`] runs the last one stays, with its pending nodes. A run
/// with a body that the fact generator does not support stays too.
fn infer_rows(
    a: &Analysis,
    built: &Built,
    rows: &frames::ClauseDynRows,
    dests: &frames::ValueDests,
) -> crate::analysis::callgraph::Inference {
    // The constructs with no full facts that the caller noted before: they
    // stay, in their order.
    // The marker of plan stage R0z C10 stays a marker (`take_pending_raw`).
    let before = crate::analysis::clause::take_pending_raw();
    let _ = crate::analysis::clause::take_kept();
    let _ = frames::take_value_found();
    let mut inf = crate::analysis::callgraph::infer(a, built, None);
    let mut row_runs = 1;
    let mut dest_runs = 1;
    loop {
        let mut found = frames::take_clause_dyn_found();
        found.retain(|&(b, k)| !arg_shadow_gap(built, &inf.sums, (b, k)));
        let dests_found = frames::take_value_found();
        // A body that the fact generator does not support takes the program
        // out of scope (or to rule G), so the rows stay pending, as before
        // the stage: another run costs time and changes no result in scope.
        if inf.facts.values().any(Result::is_err) {
            break;
        }
        let new_rows = row_runs < DYN_ROW_RUNS && rows.add(&found);
        // The destinations of the function values that the run found (plan
        // stage R0z O97B, part 2). A destination that the last run found
        // and that the facts do not have keeps the program out of scope
        // unless the facts reject it (R-VDEST).
        let new_dests = !dests_found.is_empty();
        if new_dests && dest_runs >= VALUE_DEST_RUNS {
            crate::analysis::clause::note_pending(Unsupported {
                group: Group::C,
                reason: VALUE_DEST_MISS.to_string(),
            });
            break;
        }
        if new_dests {
            dests.add(&dests_found);
        }
        if !new_rows && !new_dests {
            break;
        }
        row_runs += usize::from(new_rows);
        dest_runs += usize::from(new_dests);
        // The notes of the run that does not stay.
        let _ = crate::analysis::clause::take_pending();
        let _ = crate::analysis::clause::take_errors();
        let _ = crate::analysis::clause::take_pending_escapes();
        let _ = crate::analysis::clause::take_kept();
        inf = crate::analysis::callgraph::infer(a, built, None);
    }
    let _ = frames::take_clause_dyn_found();
    let now = crate::analysis::clause::take_pending_raw();
    for u in before.into_iter().chain(now) {
        crate::analysis::clause::restore_pending(u);
    }
    inf
}

/// True if a row that only the analysis finds at block `k` of body `b` (a
/// clause, or a body inside a clause) keeps the pending rule
/// ([`infer_rows`], plan stage R0z Z7, the reviews of Z7).
///
/// (a) The row can hold references across the operation: a clause on the
/// way has a parameter that holds a reference, or the node runs a function
/// value or gives the callee a function value or a value that holds a
/// reference (the copy of the frame of the value holds the references of
/// its environment). (b) The function (or closure) below the clauses can
/// wait at a `multi` operation of a handler of a caller by itself, at a
/// node that the facts know before the analysis or at a run of a function
/// value (a local closure, a value), which can perform such an operation.
///
/// Then the re-entry of the function runs again the code before the node
/// that runs the clause, and its changes reach the shadow variable of the
/// parameter (stage R0k-c2 fix 1) or the copy of the frame of the value:
/// a false W0301 (`fixes/r0z7/z1_reentry_assign_ok`, `z3_value_noreentry_ok`,
/// `g1_splice_closure_ok`, `g3_closure_outside_ok`, `c5_capture_own_row_ok`).
/// Main gives the same false W0301 for a static row of the clause (issue
/// #79). The row stays pending, so such a program keeps the weak form, as
/// before the stage.
fn arg_shadow_gap(
    built: &Built,
    sums: &crate::analysis::Summaries,
    (b, k): (weft_ir::BodyId, weft_ir::BlockId),
) -> bool {
    let p = &built.program;
    let tys = &built.tys;
    let Some(chain) = handlers::clause_chain(p, b) else {
        return false;
    };
    let holds = |t: weft_ir::TyId| {
        crate::analysis::sig::is_ref(tys, t)
            || crate::analysis::sig::holds_refs(tys, t)
            || matches!(tys.try_get(t), Some(weft_ir::Ty::Fn(_)))
    };
    let ref_param = chain.iter().any(|&cb| {
        p.body(cb).is_some_and(|x| {
            matches!(x.kind, weft_ir::BodyKind::Clause(..))
                && x.params.iter().any(|&l| {
                    x.local(l).is_some_and(|d| {
                        crate::analysis::sig::is_ref(tys, d.ty)
                            || crate::analysis::sig::byval_refs(tys, d.ty)
                    })
                })
        })
    });
    let env_refs = p.body(b).is_some_and(|x| {
        let op_ty = |o: &weft_ir::Operand| match o {
            weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => {
                x.local(q.local).map(|d| d.ty)
            }
            _ => None,
        };
        x.blocks
            .get(k.index())
            .is_some_and(|blk| match &blk.term.kind {
                weft_ir::TermKind::Call { callee, args, .. } => {
                    matches!(callee, weft_ir::Callee::Value(_))
                        || args.iter().any(|a| op_ty(a).is_none_or(holds))
                }
                _ => false,
            })
    });
    if !ref_param && !env_refs {
        return false;
    }
    let Some(&root) = chain.last() else {
        return false;
    };
    // A node of the function or of a body that splices into it (not a
    // clause) that can wait at a `multi` operation of a caller by itself.
    p.bodies.iter().enumerate().any(|(i, x)| {
        let sb = weft_ir::BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        handlers::splice_root(p, sb) == root
            && handlers::clause_chain(p, sb).is_none()
            && x.blocks.iter().any(|blk| {
                !blk.cleanup
                    && (matches!(
                        blk.term.kind,
                        weft_ir::TermKind::Call {
                            callee: weft_ir::Callee::Value(_),
                            ..
                        }
                    ) || (frames::row_multi(p, tys, sums, sb, &blk.term.kind)
                        && !frames::runs_row_clause(p, tys, sums, sb, &blk.term.kind)))
            })
    })
}

/// W0701 (`docs/ir.md` 6.8): a public function with no stated row whose
/// inferred row `e` changes a place or performs an effect. The effects of a
/// function parameter pass through with no syntax, so a row with only
/// pass-through parameters has nothing to state. The text is the text of
/// the old inference (`Lower::effect_text`).
fn w0701(a: &Analysis, f: crate::FnId, e: &crate::program::EffectSig) -> Option<Diagnostic> {
    use crate::effects;
    use weft_syntax::diag::Code;
    let prog = &a.program;
    let def = prog.fns.get(f.index())?;
    let declared = def.sig.declared;
    let to_state = !e.muts.is_empty() || !e.named.is_empty();
    if !def.is_pub || declared || !to_state || def.decl.is_extern {
        return None;
    }
    let mut parts: Vec<String> = Vec::new();
    if !e.muts.is_empty() {
        // Each caller must be able to name the place (ADR 0027): the smallest
        // place around it that has a public name.
        let audience = prog.audience(def.module);
        let mut ps: Vec<String> = Vec::new();
        for m in &e.muts {
            let text = crate::program::public_place(prog, audience, m, &def.sig.params)
                .filter(|t| t.renamed || t.hidden.is_some())
                .map_or_else(|| m.text.clone(), |t| t.text);
            if !ps.contains(&text) {
                ps.push(text);
            }
        }
        parts.push(format!("mut({})", ps.join(", ")));
    }
    parts.extend(
        e.named
            .iter()
            .map(|n| effects::written(prog, def.module, n).unwrap_or_else(|| n.clone())),
    );
    let mut d = Diagnostic::error(
        Code::W0701,
        format!(
            "public function `{}` must state its effects: `/ {}`",
            def.name,
            parts.join(", ")
        ),
        def.decl.name.span,
    );
    // An effect that this module cannot name shows its identity. The note
    // tells why.
    for n in &e.named {
        if !effects::is_std(n) && effects::written(prog, def.module, n).is_none() {
            let hidden = effects::seen(prog, def.module, n);
            d = d.note(effects::unnamed_note(n, hidden));
        }
    }
    d.unit = prog.mods.get(def.module.index()).map_or(0, |m| m.unit);
    Some(d)
}

/// The summary of each function of the IR that a call can run (`docs/ir.md`
/// 6.7): the fixpoint of `crate::analysis::callgraph`.
///
/// A function with a stated signature (also an extern function) gets the
/// summary of its signature (`crate::analysis::sig`), with the parts that
/// its body gives. A function with no stated signature gets the summary of
/// its body.
pub fn summaries(a: &Analysis, built: &Built) -> crate::analysis::Summaries {
    crate::analysis::callgraph::infer(a, built, None).sums
}

/// The facts of body `index` of the analysis from the `ir` pipeline: the
/// facts of its declarations and of its IR. A preview for a body of a
/// program that is not in scope (plan stage F4).
///
/// # Errors
///
/// Returns [`Unsupported`] if the body has no IR or a construct that the
/// fact generator does not support yet.
pub fn preview(a: &Analysis, built: &Built, index: usize) -> Result<FnFacts, Unsupported> {
    let unsupported = |reason: &str| Unsupported {
        group: Group::A,
        reason: reason.to_string(),
    };
    let entry = match built.entries.get(index).map(|e| &e.outcome) {
        Some(Outcome::Built(b)) => *b,
        _ => return Err(unsupported("the body has no IR")),
    };
    let decl = a
        .decls
        .get(index)
        .ok_or_else(|| unsupported("no such body"))?;
    let mut facts = seed(decl);
    let sums = summaries(a, built);
    emit_body(a, built, &sums, index, entry, &mut facts)?;
    Ok(facts)
}

/// The group of a construct that the fact generator of stage F4 does not
/// support, from the text of the reason.
fn later_group(why: &str) -> Group {
    let has = |w: &str| why.contains(w);
    // A clause of a local handler that gives a value back (stage R0h): the
    // analysis refuses it, and its group stays D.
    if why == crate::analysis::clause::GIVES_BACK {
        return Group::D;
    }
    if has("loop") || has("iterator") {
        Group::B
    } else if has("closure") || has("function value") || has("environment") {
        Group::C
    } else if has("handler") || has("capabilit") || has("continuation") {
        Group::D
    } else if has("task") || has("scope") {
        Group::E
    } else if has("type parameter") {
        Group::F
    } else {
        Group::A
    }
}

/// The error of α as an [`Unsupported`] of the fact generator.
fn unsupported(e: &alpha::AlphaError) -> Unsupported {
    let reason = match e {
        alpha::AlphaError::Later(why) => (*why).to_string(),
        alpha::AlphaError::NeedsValue { local } => {
            format!("a dereference of `_{}` with no value", local.0)
        }
        alpha::AlphaError::BadPlace(why) => format!("a place that does not fit its type: {why}"),
    };
    Unsupported {
        group: later_group(&reason),
        reason,
    }
}

/// Checks that the fact generator supports each construct of the component
/// `comp`: function and test bodies, the statements, the terminators that
/// run no other body (stage F4), and the calls of the functions that have a
/// summary in `sums` (stage F5).
fn check_supported(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    sums: &crate::analysis::Summaries,
    comp: &[weft_ir::BodyId],
) -> Result<(), Unsupported> {
    use weft_ir::{BodyKind, StmtKind, TermKind};
    let no = |group: Group, reason: &str| {
        Err(Unsupported {
            group,
            reason: reason.to_string(),
        })
    };
    for &bid in comp {
        let Some(b) = p.bodies.get(bid.index()) else {
            continue;
        };
        match b.kind {
            // A closure body is a component of its own in the facts of its
            // function (stage F11). A closure that a clause makes starts from
            // the states of the clause (plan stage F16). A handler in a
            // closure body: its handled body splices into the closure body,
            // and its clauses are components of the facts of the closure
            // (stage R0d).
            BodyKind::Fn(_)
            | BodyKind::Test(_)
            | BodyKind::Closure(_)
            | BodyKind::Clause(..)
            | BodyKind::Handled(_) => {}
            // A scope body splices into its site (plan stage F18), if the
            // site is a function or a test body, or a body that splices
            // into one.
            BodyKind::Scope(_) => {
                if !handlers::spliceable(p, bid) {
                    return no(Group::E, "a task scope in a nested body (stage F19)");
                }
            }
        }
        for blk in &b.blocks {
            for s in &blk.stmts {
                // The unwinder runs the `on abort` function: its summary
                // applies at the node (stage F7).
                if let StmtKind::UnwindValue(_, weft_ir::UnwindAction::OnAbort(f)) = &s.kind {
                    if let Err(why) = sums.get(*f) {
                        return no(later_group(why), why);
                    }
                }
            }
            // A call that can perform through a local handler or fail to a
            // local `Fail` handler runs a clause there (plan stages F14,
            // F15). A clause that gives a function value or a reference back
            // to the callee is in scope too (stage R0h): the analysis
            // refuses only a function value that can race
            // (`clause::call_clauses`).
            match &blk.term.kind {
                // A `handle` (stage F14).
                TermKind::Handle { .. }
                | TermKind::Goto(_)
                | TermKind::Switch { .. }
                | TermKind::Return
                | TermKind::UnwindExit
                | TermKind::Unreachable
                | TermKind::Assert { .. }
                | TermKind::IterNext { .. }
                // A call of a function value: the analysis finds the values
                // that it can be (stage F11), or the program is out of scope.
                | TermKind::Call {
                    callee: weft_ir::Callee::Value(_),
                    ..
                }
                | TermKind::Perform {
                    cap: weft_ir::CapOperand::Row(_),
                    ..
                } => {}
                TermKind::Call {
                    callee: weft_ir::Callee::Fn(f, _),
                    ..
                } => {
                    if let Err(why) = sums.get(*f) {
                        return no(later_group(why), why);
                    }
                }
                // A perform through the capability of a local handler, a
                // `resume` of the continuation of the clause (stage F14).
                TermKind::Perform {
                    cap: weft_ir::CapOperand::Local(cap),
                    ..
                } => {
                    if crate::analysis::clause::cap_handler(p, bid, cap).is_none()
                        && crate::analysis::clause::captured_cap(p, tys, bid, cap).is_none()
                    {
                        return no(
                            Group::D,
                            "a perform through a captured capability (stage F16)",
                        );
                    }
                }
                // A `resume` in a closure or in a body inside the clause: the
                // facts do not model it (no resume point of the clause), so
                // the program is in scope only if the `ir` pipeline rejects
                // it (stage R0g).
                // A `resume` in a scope body of the clause through scope
                // bodies only is a resume point of the clause (plan stage
                // R0z Z5, `clause::resume_point`).
                TermKind::Resume { kont, .. } => {
                    if crate::analysis::clause::resume_point(p, bid, kont).is_none() {
                        crate::analysis::clause::note_kont_pending(p, bid);
                    }
                }
                // The task terminators of a body that splices into a
                // function or a test body (plan stage F18). A spawn needs
                // its own scope in the bodies that splice there.
                // A `join` or a `detach` in a closure body ends a handle of
                // the interface (part `joins`, O3-9).
                TermKind::ScopeWait { .. } | TermKind::Join { .. } | TermKind::Detach { .. }
                    if handlers::spliceable(p, bid)
                        || (p.closure_of(bid).is_some()
                            && !matches!(blk.term.kind, TermKind::ScopeWait { .. })) => {}
                TermKind::Spawn { site, .. }
                    if handlers::spliceable(p, bid) && handlers::own_spawn(p, bid, *site) => {}
                // A spawn in a closure body on a scope of its maker (plan
                // stage F19): a node that runs the closure starts the task
                // (part `tasks`), and the scope ends it.
                // Also in a scope body or a handled body inside a closure
                // body or a clause (stage R0e).
                TermKind::Spawn { site, .. }
                    if handlers::frame_of_closure_or_clause(p, bid)
                        && handlers::maker_scope(p, *site) => {}
                // A `scope`, and a `fork` (its tasks start and end at its own
                // nodes; also in a clause, plan stage F19). In a closure body
                // the captures of the branches are captures of the closure.
                TermKind::Scope { .. } | TermKind::Fork { .. } if handlers::spliceable(p, bid) => {}
                // A spawn that does not name its scope (stage R0e): the
                // analysis finds the scope from the value of the scope
                // operand, or the program is out of scope
                // (`templates::UNOWNED_SCOPE`).
                TermKind::Spawn { site, .. }
                    if handlers::spliceable(p, bid)
                        && p.spawns
                            .get(site.index())
                            .is_some_and(|d| !d.fork && d.scope.is_none()) => {}
                TermKind::Spawn { .. } => {
                    return no(Group::E, "a task of a scope that the body does not own (stage F19)")
                }
                _ => return no(Group::E, "a task in a nested body (stage F19)"),
            }
        }
    }
    Ok(())
}

/// Writes the facts of the component of the function or test body `entry`
/// (body `index` of the analysis) into `facts`, which hold the facts of its
/// declarations (`docs/ir.md` 6.1 to 6.4).
///
/// The steps: the variables of the component; the nodes and their edges
/// (the abort destinations of `frames`); the entry node, where the
/// parameters bind; the relations of the declarations; the analysis of the
/// body; then for each block that the entry reaches, the template of each
/// statement and of the terminator with the state before it; the owners of
/// the roots of the locals and the `@ uniq` flags.
///
/// # Errors
///
/// Returns [`Unsupported`] for a construct that the fact generator does not
/// support yet: a call of a function with no summary, a `perform`, a
/// `resume`, a loop, and the constructs of the groups B to F. The result is
/// the diagnostics of the W0204 store check.
pub fn emit_body(
    a: &Analysis,
    built: &Built,
    sums: &crate::analysis::Summaries,
    index: usize,
    entry: weft_ir::BodyId,
    facts: &mut FnFacts,
) -> Result<Vec<Diagnostic>, Unsupported> {
    emit_component(a, built, sums, index, entry, facts).map(|(d, _)| d)
}

/// [`emit_body`], that also gives the roots of the component: the summary
/// of the body maps its fact places back to its interface
/// (`crate::analysis::summarize`).
///
/// # Errors
///
/// The errors of [`emit_body`].
pub fn emit_component(
    a: &Analysis,
    built: &Built,
    sums: &crate::analysis::Summaries,
    index: usize,
    entry: weft_ir::BodyId,
    facts: &mut FnFacts,
) -> Result<(Vec<Diagnostic>, alpha::Roots), Unsupported> {
    emit_parts(a, built, sums, index, entry, facts).map(|e| (e.diags, e.roots))
}

/// What [`emit_parts`] makes next to the facts of a component: the tables
/// that map the IR to the facts. The fact oracle of the interpreter
/// (`docs/ir.md` 8.5) reads them.
#[derive(Clone, Debug)]
pub struct Emitted {
    /// The diagnostics of the W0204 store check.
    pub diags: Vec<Diagnostic>,
    /// The roots of the component.
    pub roots: alpha::Roots,
    /// The node of each IR location.
    pub table: nodes::NodeTable,
    /// The variables of the component.
    pub vars: vars::Vars,
    /// The versions of each part with a variable of its own.
    pub parts: Vec<holders::PartVersions>,
    /// The versions of each heap slot.
    pub slots: Vec<holders::SlotVersions>,
    /// The entry node: the parameters bind there.
    pub entry_node: weft_facts::NodeId,
    /// The type table, with the types that the fact generator interned.
    pub tys: weft_ir::TyTable,
    /// The number of nodes of the component of the entry body: the nodes of
    /// the closure bodies come after them.
    pub entry_nodes: usize,
    /// The entry node of each closure body of the component.
    pub closure_entries: Vec<(weft_ir::BodyId, weft_facts::NodeId)>,
    /// The entry node of each clause body of the component (plan stage
    /// F14).
    pub clause_entries: Vec<(weft_ir::BodyId, weft_facts::NodeId)>,
    /// The `Main` node of the `handle` of each handled body of the component
    /// (plan stage F14): the handled body splices in after it.
    pub handled_entries: Vec<(weft_ir::BodyId, weft_facts::NodeId)>,
    /// The aborts (a failure, an `assert`) of the summaries that the entry
    /// body applies at its calls of function values.
    pub aborts: std::collections::BTreeSet<crate::analysis::summary::Abort>,
    /// The runs of the function values of the interface at the run nodes of
    /// the entry body, each with `many` (stage F12).
    pub runs: Vec<(crate::analysis::transfer::RunOf, bool)>,
    /// The state at each `Return` of the entry body.
    pub returns: Vec<crate::analysis::State>,
    /// The references that the entry body leaves in a heap slot at a
    /// `Return` and that can be invalid there (`Summary::stale`).
    pub stale: std::collections::BTreeSet<PlaceId>,
    /// The references that a second run of the body makes invalid
    /// (`Summary::stale_again`).
    pub stale_again: std::collections::BTreeSet<PlaceId>,
    /// The places of the part `Summary::self_read`.
    pub self_read: std::collections::BTreeSet<PlaceId>,
    /// A run node of the entry body runs code of a caller that can resume
    /// more than once.
    pub code_multi: bool,
    /// A run node of the entry body runs a function value that the body
    /// does not know, or applies a summary with the part `unknown_runs`
    /// (plan stage R0i fix).
    pub code_unknown: bool,
    /// The parameters that a callee can use more than one time
    /// (`Handlers::dup_args`).
    pub dup_args: std::collections::BTreeSet<u32>,
    /// The places that the body gives to operations of handlers of a caller.
    pub op_places: crate::analysis::clause::OpNodes,
    /// The `lends_mut` of the summaries that the entry body applies and that
    /// a caller does not apply again (`templates::Em::own_lends`).
    pub own_lends: Vec<(weft_facts::NodeId, PlaceId)>,
    /// The `lends_mut` of the values of the parameters that the entry body
    /// runs: a caller applies these values (`templates::Em::value_lends`).
    pub value_lends: Vec<(weft_facts::NodeId, PlaceId)>,
    /// What the function values and the callees that a node runs give to an
    /// operation (`clause::Handlers::cap_given`).
    pub cap_given: std::collections::BTreeSet<(weft_facts::NodeId, Option<weft_facts::PlaceId>)>,
    /// The pairs of places of `Summary::self_kept` of the entry body.
    pub self_kept: Vec<crate::analysis::apply::Pair>,
    /// The pairs of the changes through the result of an operation of a
    /// caller (`caller_pairs`, hole hunt round 82).
    pub caller_kept: Vec<crate::analysis::apply::Pair>,
    /// The nodes that perform an effect only for the row (issue #187,
    /// `Handlers::row_only_at`).
    pub row_only_at: std::collections::BTreeSet<(weft_facts::NodeId, String)>,
    /// The places that a callee changes only in its row
    /// (`Handlers::row_muts_at`).
    pub row_muts_at: std::collections::BTreeSet<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// The site and the counts of each node that performs an effect through
    /// the row (`perform_sites`).
    pub perform_sites: crate::analysis::summarize::PerformSites,
    /// A call of the entry body applies a summary with the part
    /// `caller_muts` and passes it on (stage R0h fix,
    /// `Handlers::caller_muts_at`).
    pub caller_muts: bool,
    /// The body reads a place through the result of an operation of a caller
    /// (`Summary::caller_reads`, hole hunt round 82).
    pub caller_reads: bool,
    /// The join of the states of the entry body before each terminator and
    /// each closure literal (with closures in the component).
    pub made: Option<crate::analysis::State>,
    /// The summary of each closure of the component: a caller of the
    /// function applies it to a closure that the function gives back.
    pub closures: Vec<(weft_ir::ClosureId, crate::analysis::Summary)>,
    /// Each capability of each local handler of the component in the facts
    /// (`performs_at`). The first entry of a handler is the capability of
    /// the table of the component; a closure body with its own table gives
    /// more (stage O97, issue #97). The fact oracle reads it (plan stage
    /// F17.2).
    pub handler_caps: Vec<(weft_ir::HandlerId, weft_facts::CapId)>,
    /// Each node of a perform of a closure body through a captured
    /// capability, with each handler whose clause the perform can run
    /// (stage O97, issue #97). The fact oracle reads it (A5).
    pub cap_runs: Vec<(weft_facts::NodeId, weft_ir::HandlerId)>,
    /// The task handle parameters that the entry body joins on each path
    /// (part `joins` of the summary, plan stage F18).
    pub joins: Vec<u32>,
    /// The task handle parameters that the entry body joins on each path of
    /// an abort (part `abort_joins` of the summary, follow-up F19.3).
    pub abort_joins: Vec<u32>,
    /// The values of the interface (index, capture) after whose run the
    /// entry body can perform or abort (`Run::then`, follow-up F19.4).
    pub then_runs: Vec<(u32, bool)>,
    /// The values of the interface (index, capture) that the entry body can
    /// hold across an abort before it runs them (`Run::before`).
    pub before_runs: Vec<(u32, bool)>,
    /// How the entry body runs each function value of the interface that it
    /// runs as a task (part `runs`, plan stage F19).
    pub task_hows: Vec<crate::analysis::tasks::RawHow>,
    /// The places of the tasks that run while the entry body runs each
    /// function value of the interface as code that is not a task
    /// (`Run::during`, stage R0e fix, OR7).
    pub run_during: Vec<crate::analysis::tasks::RawDuring>,
    /// The order of the runs of the values of the interface (`Run::turns`).
    pub turns: std::collections::BTreeMap<(u32, bool), crate::analysis::summary::Turns>,
    /// The tasks that are `opaque` only because they run code of a caller.
    pub code_opaque: Vec<weft_facts::TaskId>,
    /// The effects that a task of the entry body performs through a
    /// handler of a caller (part `task_effects`, plan stage F19).
    pub task_effects: std::collections::BTreeSet<String>,
    /// The facts of the part `waits` of the entry body (follow-up F19.5).
    pub waits: crate::analysis::tasks::WaitRaw,
    /// The tasks of the calls that stand for the tasks that can run while a
    /// clause of a local handler runs (follow-up F19.5,
    /// `templates::wait_tasks`). The fact oracle reads them.
    pub wait_tasks: Vec<templates::WaitTask>,
    /// The type parameters of the values that a generic entry body drops
    /// (part `drops`, plan stage F20, [`generic`]).
    pub drops: std::collections::BTreeSet<u32>,
    /// The type parameters of the values that a generic entry body holds
    /// across a node that can abort or resume more than once (part `holds`).
    pub holds: std::collections::BTreeSet<u32>,
    /// The type parameters of the part `Summary::lost`.
    pub lost: std::collections::BTreeSet<u32>,
    /// The type parameters of the values that a `fork` branch of a generic
    /// entry body captures (part `forks`).
    pub forks: std::collections::BTreeSet<u32>,
    /// The type parameters of the values that a generic entry body moves
    /// (part `relocates`).
    pub relocates: std::collections::BTreeSet<u32>,
    /// The part `Summary::copied` of a generic entry body.
    pub copied: std::collections::BTreeSet<u32>,
    /// The part `Summary::held_over` of a generic entry body.
    pub held_over: std::collections::BTreeSet<(u32, (u32, bool))>,
    /// The results that a generic entry body holds across code of a caller
    /// (part `held_results`, plan stage R0z GENERIC, [`gret`]).
    pub held_results: std::collections::BTreeSet<crate::analysis::summary::HeldResult>,
    /// The `rc` groups that the frames of the component hold a reference
    /// into across a `multi` operation of a handler of a caller (part
    /// `row_refs`, plan stage R0z Z2, fix 1).
    pub row_refs: crate::analysis::summary::RowRefs,
    /// The row bounds of the parameters (part `row_bounds`, ADR 0014).
    pub row_bounds: crate::analysis::summary::RowBounds,
}

/// [`emit_component`], that gives all the tables of [`Emitted`].
///
/// # Errors
///
/// The errors of [`emit_body`].
pub fn emit_parts(
    a: &Analysis,
    built: &Built,
    sums: &crate::analysis::Summaries,
    index: usize,
    entry: weft_ir::BodyId,
    facts: &mut FnFacts,
) -> Result<Emitted, Unsupported> {
    use std::collections::BTreeMap;
    // The notes of the emit are notes of this entry body (`components_split`).
    let _emit_of = crate::analysis::clause::EmitOf::enter(index);
    let p = &built.program;
    let comp = component(built, entry);
    let mut tys = built.tys.clone();
    check_supported(p, &tys, sums, &comp)?;
    // A generic body: a type parameter is linear while the facts of the
    // component come (plan stage F20, `generic`).
    let is_generic = generic::is_generic(p, &tys, &comp);
    let _generic_body = is_generic.then(crate::props::GenericBody::enter);
    let body = p
        .bodies
        .get(entry.index())
        .ok_or_else(|| unsupported(&alpha::AlphaError::BadPlace("no body".to_string())))?;
    // The summary of each closure of the component, in the terms of its
    // interface (`docs/ir.md` 6.7): an inner closure first, as a maker has a
    // lower id than its closures.
    let closures: Vec<weft_ir::BodyId> = comp
        .iter()
        .copied()
        .filter(|&b| p.closure_of(b).is_some())
        .collect();
    // The bodies of each closure: the closure body, and the handled bodies,
    // the clauses and the scope bodies inside it (stage R0d). They splice
    // into the closure body, as those of a function body splice into it.
    let units = closure_units(p, &comp);
    let with_closures;
    let sums: &crate::analysis::Summaries = if closures.is_empty() {
        sums
    } else {
        let mut all = sums.clone();
        for &cb in closures.iter().rev() {
            let unit = units.get(&cb).map_or(&[][..], Vec::as_slice);
            let s = closure_summary(a, built, &all, (cb, unit))?;
            if let Some((c, _)) = p.closure_of(cb) {
                all.insert_closure(c, s);
            }
        }
        with_closures = all;
        &with_closures
    };
    // The row bounds of the parameters (ADR 0014): the flows of the
    // component give them.
    let saved_bounds = flows::begin(entry);
    let vars = vars::Vars::build(p, &mut tys, facts, &comp);
    let mut roots = alpha::Roots::default();
    roots.set_field_places(&a.program);
    // The abort destinations of each node (`docs/ir.md` 6.5), of the entry
    // body and of the handled bodies and the clauses of the component.
    let framed: Vec<weft_ir::BodyId> = comp
        .iter()
        .copied()
        .filter(|&b| alpha::unit_closure(p, b).is_none())
        .collect();
    let frames = frames::Frames::of_bodies(p, &tys, sums, &framed);
    // The entry node: the parameters bind there. It is node `n0`, as in the
    // old lowering: the hypothesis `bound_before_use` of the proof link
    // starts at `n0` (`proofs/link/lints/unbound_use.dl`).
    let sp = weft_facts::Span {
        lo: body.origin.span.lo,
        hi: body.origin.span.hi,
    };
    let entry_node = facts.add_ir_node(sp, "entry", "entry", "");
    let mut table = nodes::NodeTable::default();
    // The handled bodies splice into the component of their site
    // (`docs/ir.md` 6.1, plan stage F14).
    let splices = handlers::Splices::new(p, &comp);
    let spliced = splices.of(entry);
    for &b in &spliced {
        table.add_body(p, &tys, b, facts, &frames);
    }
    for &b in &spliced {
        table.splice(p, facts, b, &frames);
    }
    if let Some(first) = table.first(entry, body.entry, nodes::NORMAL) {
        facts.cfg_edge.push((entry_node, first));
    }
    let mut hx = crate::analysis::clause::Handlers::default();
    // The closures that get parameter seeds (stage RCODE-P1).
    let seed_sites = seeds::sites(p, &tys, is_generic, &comp, entry);
    hx.seed_ok = (
        seed_sites
            .direct
            .keys()
            .chain(&seed_sites.multi)
            .copied()
            .collect(),
        seed_sites
            .via
            .iter()
            .chain(&seed_sites.multi)
            .copied()
            .collect(),
    );
    hx.seed_given.clone_from(&seed_sites.given);
    let site_states: std::collections::BTreeMap<
        (weft_ir::BodyId, weft_ir::BlockId),
        Option<crate::analysis::State>,
    >;
    let sig = a
        .decls
        .get(index)
        .and_then(|b| b.func)
        .and_then(|f| a.program.fns.get(f.index()))
        .map(|def| &def.sig);
    let (params, ret_places) = match sig {
        Some(sig) => {
            let ps = decls::params(
                p,
                &mut tys,
                facts,
                &mut roots,
                entry,
                sig,
                &built.plain_params,
            )
            .map_err(|e| unsupported(&e))?;
            decls::signature(p, &tys, facts, &mut roots, sig, &ps.bases);
            let rp = decls::ret_places(p, &tys, facts, &mut roots, entry, sig, &ps.bases);
            (ps.entry, rp)
        }
        None => (Vec::new(), None),
    };
    let task_ids = decls::tasks(p, &comp, facts);
    let mut init = decls::entry_state(p, entry, &params).map_err(|e| unsupported(&e))?;
    // A task handle parameter holds a task of a caller (plan stage F18).
    for (j, &l) in body.params.iter().enumerate() {
        let task = body
            .local(l)
            .is_some_and(|d| crate::analysis::tasks::is_task(&tys, d.ty));
        if task {
            let j = u32::try_from(j).unwrap_or(u32::MAX);
            crate::analysis::tasks::add_iface(&mut init, (entry, l), &[], j);
        }
    }
    let mut cycles = crate::analysis::widen::Cycles::of(p, &comp);
    cycles.add_handlers(p, &comp, &frames);
    cycles.add_rows(p, &tys, sums, &comp);
    cycles.add_captured(p, &tys, &comp);
    // The re-entry edges after a node that can wait at a `multi` operation
    // of a handler of a caller (OL-R2a, plan stage F16).
    let mut known: std::collections::BTreeSet<(weft_ir::BodyId, weft_ir::BlockId)> = spliced
        .iter()
        .copied()
        .flat_map(|b| {
            frames::row_multi_nodes(p, &tys, sums, b)
                .into_iter()
                .map(move |x| (b, x))
        })
        .collect();
    table.row_reentry_edges(p, facts, entry, &known.iter().copied().collect::<Vec<_>>());
    clause_row_edges(&mut table, p, &tys, sums, facts, &frames, entry, &spliced);
    let states = loop {
        let st = {
            let mut cx = crate::analysis::Cx {
                p,
                tys: &mut tys,
                facts,
                roots: &mut roots,
                sums,
                cycles: &cycles,
                hx: &mut hx,
            };
            crate::analysis::run(&mut cx, entry, init.clone()).map_err(|e| unsupported(&e))?
        };
        // Run nodes whose function values can resume more than once, that
        // the analysis found: they get re-entry edges, and the analysis runs
        // again with their cycles (plan stage F16).
        let new = new_rows(&hx, &mut known);
        if new.is_empty() && !hx.waiting.stale {
            real_row_cycles(&mut cycles, p, &comp, &hx);
            break st;
        }
        row_cycles(&mut cycles, p, &comp, &hx, &new);
        table.row_reentry_edges(p, facts, entry, &new);
        hx = fresh_handlers(&mut hx);
    };
    // The second node of the run of each spawn whose task runs a value more
    // than once (plan stage R0z Z9a).
    table.again_nodes(p, facts, &hx.again_spawns);
    // The late slots of the run nodes of function values (plan stage R0z
    // Z9c-B, S1).
    table.late_slot_nodes(p, facts, &frames, &hx.late_slots);
    // The dispatches of the component (plan stage R0z Z6), after the last
    // run of the analysis.
    dispatch_checks(p, &spliced, &hx, &known, &table, facts);
    let mut uniq: BTreeMap<weft_facts::VarId, bool> = BTreeMap::new();
    let mut holders = holders::Holders::new(vars.holder_parts());
    holders.mark_lists(&vars.list_vars());
    param_slots(p, &mut tys, facts, &mut roots, &mut holders, entry);
    entry_fields(
        p,
        &mut tys,
        facts,
        &mut roots,
        &mut holders,
        (entry, entry_node),
    );
    let unset = unset::Unset::new(
        &mut unset::Parts {
            p,
            tys: &mut tys,
            facts,
            roots: &mut roots,
            vars: &vars,
        },
        &comp,
        &mut holders,
    );
    let has_tasks = !task_ids.is_empty();
    hx.task_ids = task_ids;
    hx.no_runtime = a.decls.iter().any(|b| b.no_runtime);
    let joins: Vec<u32>;
    let abort_joins: Vec<u32>;
    let fn_then: Vec<(u32, bool)>;
    let fn_before_at: Vec<(u32, bool, weft_facts::NodeId)>;
    let fn_before_in: Vec<(u32, bool)>;
    let mut task_hows: Vec<crate::analysis::tasks::RawHow>;
    let fn_plain_at: Vec<(u32, bool, weft_facts::NodeId)>;
    let fn_inner_hows: Vec<crate::analysis::tasks::RawHow>;
    let mut fn_aparts: crate::analysis::apart::Aparts;
    let fn_task_with: Vec<(weft_facts::TaskId, u32, bool)>;
    let fn_task_runs: Vec<(weft_facts::TaskId, u32, bool, bool)>;
    let fn_unself: std::collections::BTreeSet<(u32, bool)>;
    let fn_run_at: Vec<(u32, bool, weft_facts::NodeId)>;
    let fn_run_multi: Vec<weft_facts::NodeId>;
    let fn_run_lends: std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>;
    let fn_run_reads: std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>;
    let fn_inherited: Vec<crate::analysis::tasks::Inherited>;
    let fn_turn_at: Vec<crate::analysis::tasks::TurnAt>;
    let mut task_effects: std::collections::BTreeSet<String>;
    let mut fn_waits: crate::analysis::tasks::WaitRaw;
    let mut w0314: Vec<(weft_ir::Span, String)>;
    let mut task_end_list: Vec<(weft_facts::TaskId, weft_facts::NodeId)>;
    let mut task_frames: Vec<(weft_facts::TaskId, weft_facts::VarId)>;
    let code_opaque: Vec<weft_facts::TaskId>;
    // The calls of the nodes of the body itself can give pairs to the caller
    // (`apply::Passed`); the calls of its closures and clauses cannot.
    hx.pass_entry = Some(entry);
    let stored = {
        let mut em = templates::Em {
            p,
            sema: &a.program,
            tys: &mut tys,
            facts,
            roots: &mut roots,
            vars: &vars,
            holders: &mut holders,
            body: entry,
            cleanup: false,
            ret_places: ret_places.as_deref(),
            uniq: &mut uniq,
            skip_s: None,
            taken: Vec::new(),
            sums,
            cycles: &cycles,
            stored: Vec::new(),
            at: (weft_ir::BlockId(0), 0),
            returns: Vec::new(),
            runs: Vec::new(),
            kept: Vec::new(),
            code_multi: false,
            code_unknown: false,
            run_nodes: Vec::new(),
            run_multi: Vec::new(),
            own_lends: Vec::new(),
            run_lends: Vec::new(),
            run_reads: Vec::new(),
            value_lends: Vec::new(),
            copy_lends: Vec::new(),
            run_writes: std::collections::BTreeSet::new(),
            task_runs: Vec::new(),
            task_with: Vec::new(),
            second: std::collections::BTreeMap::new(),
            made_kept: Vec::new(),
            inner_hows: Vec::new(),
            ifaces: None,
            maker_site: None,
            maker_runs: Vec::new(),
            maker_at: std::collections::BTreeSet::new(),
            run_at: Vec::new(),
            then_runs: Vec::new(),
            before_runs: Vec::new(),
            before_at: Vec::new(),
            run_during: Vec::new(),
            turn_at: Vec::new(),
            in_task: None,
            in_task_self: false,
            unself: std::collections::BTreeSet::new(),
            code_opaque: Vec::new(),
            task_nodes: Vec::new(),
            late_nodes: Vec::new(),
            wait_nodes: Vec::new(),
            abort_starts: Vec::new(),
            waits: crate::analysis::tasks::WaitRaw::default(),
            started: Vec::new(),
            task_effects: std::collections::BTreeSet::new(),
            w0314: Vec::new(),
            task_end_list: Vec::new(),
            task_frames: Vec::new(),
            last: (!closures.is_empty()).then(crate::analysis::State::new),
            runtime_starts: a.decls.get(index).is_some_and(|d| d.started),
            aborts: std::collections::BTreeSet::new(),
            union: (!closures.is_empty()).then(crate::analysis::State::new),
            sites: Some(seed_sites.direct.values().map(|&k| (k, None)).collect()),
            temp_src: std::collections::HashMap::new(),
            hx: &mut hx,
        };
        templates::entry(&mut em, entry_node, &params).map_err(|e| unsupported(&e))?;
        emit_blocks(&mut em, &table, &frames, &states, body).map_err(|e| unsupported(&e))?;
        if has_tasks {
            templates::task_ends(&mut em);
        }
        fn_plain_at = plain_at(&em.run_at, &em.maker_at);
        fn_aparts = crate::analysis::apart::Aparts::new(
            (p, em.tys),
            em.facts,
            em.roots,
            &em.runs,
            &em.second,
        );
        fn_aparts.set_runs(hows_lends(&em), std::mem::take(&mut em.run_writes));
        fn_aparts.add_own(&em.hx.own_writes);
        task_hows = crate::analysis::tasks::task_hows(
            em.facts,
            &em.task_runs,
            &fn_plain_at,
            &em.task_with,
            &fn_aparts,
        );
        fn_unself = std::mem::take(&mut em.unself);
        fn_inner_hows = std::mem::take(&mut em.inner_hows);
        fn_task_with = std::mem::take(&mut em.task_with);
        fn_task_runs = std::mem::take(&mut em.task_runs);
        fn_run_at = std::mem::take(&mut em.run_at);
        fn_run_multi = std::mem::take(&mut em.run_multi);
        fn_run_lends = only_run_lends(em.facts, &std::mem::take(&mut em.run_lends));
        fn_run_reads = only_runs(&em.facts.reads_at, &std::mem::take(&mut em.run_reads));
        fn_inherited = std::mem::take(&mut em.run_during);
        fn_turn_at = std::mem::take(&mut em.turn_at);
        fn_then = then_runs(em.facts, &fn_run_at, &em.then_runs);
        fn_before_at = std::mem::take(&mut em.before_at);
        fn_before_in = std::mem::take(&mut em.before_runs);
        code_opaque = std::mem::take(&mut em.code_opaque);
        task_effects = std::mem::take(&mut em.task_effects);
        fn_waits = waits_of_calls(std::mem::take(&mut em.waits), &table);
        w0314 = std::mem::take(&mut em.w0314);
        task_end_list = std::mem::take(&mut em.task_end_list);
        task_frames = std::mem::take(&mut em.task_frames);
        let exits = return_nodes(&table, entry, body);
        joins = crate::analysis::tasks::must_joins(
            &em.facts.cfg_edge,
            entry_node,
            &exits,
            &em.hx.iface_joins,
            false,
        );
        abort_joins = crate::analysis::tasks::must_joins(
            &em.facts.cfg_edge,
            entry_node,
            &abort_exit_nodes(&table, entry, body),
            &em.hx.iface_joins,
            true,
        );
        site_states = em.sites.take().unwrap_or_default();
        (
            em.stored,
            em.aborts,
            em.union,
            em.runs,
            em.returns,
            em.last,
            (em.code_multi, em.code_unknown, em.own_lends, em.value_lends),
        )
    };
    let (
        mut stored,
        aborts,
        union,
        mut runs,
        returns,
        last,
        (code_multi, code_unknown, own_lends, value_lends),
    ) = stored;
    hx.pass_entry = None;
    runs_after(&mut runs, &cycles);
    let closure_sums: Vec<(weft_ir::ClosureId, crate::analysis::Summary)> = closures
        .iter()
        .filter_map(|&cb| p.closure_of(cb).map(|(c, _)| c))
        .filter_map(|c| sums.closure(c).ok().map(|s| (c, s.clone())))
        .collect();
    // The facts of each closure body, instantiated (`docs/ir.md` 6.5): a
    // `Kept` capture is the place of the variable of the maker, and the body
    // starts with the values that the maker has where the closure can run.
    let entry_nodes = facts.nodes.len();
    let mut unions: std::collections::HashMap<weft_ir::BodyId, crate::analysis::State> =
        std::collections::HashMap::new();
    if let Some(u) = union {
        unions.insert(entry, u);
    }
    let mut made_in_clauses = crate::analysis::State::new();
    let mut closure_entries = Vec::new();
    let mut closure_runs: Vec<crate::analysis::clause::ClauseRun> = Vec::new();
    let mut closure_escapes: Vec<(weft_ir::HandlerId, crate::analysis::clause::Escape)> =
        Vec::new();
    // The facts of each clause body (plan stage F14): a component of the
    // function, from the join of the states at the performs that run it. A
    // clause has a lower id than the clauses inside it, so the performs
    // that run an inner clause are in the facts before it. The clauses come
    // before the closures: a closure that a clause makes starts from the
    // states of the clause.
    let task_ids_all = hx.task_ids.clone();
    let mut closure_diags: Vec<Diagnostic> = Vec::new();
    let mut clause_entries = Vec::new();
    let mut clause_stored: Vec<(weft_ir::BodyId, templates::Stored)> = Vec::new();
    // A clause inside a closure body is a part of the facts of the closure
    // (stage R0d, [`emit_closure`]).
    let mut clause_bodies: Vec<weft_ir::BodyId> = comp
        .iter()
        .copied()
        .filter(|&b| {
            p.body(b)
                .is_some_and(|x| matches!(x.kind, weft_ir::BodyKind::Clause(..)))
                && alpha::unit_closure(p, b).is_none()
        })
        .collect();
    clause_bodies.sort();
    let mut clause_hows: Vec<crate::analysis::tasks::RawHow> = Vec::new();
    let mut fn_clause_turns = Vec::new();
    let mut fn_clause_at: Vec<(weft_ir::BodyId, (u32, bool, weft_facts::NodeId))> = Vec::new();
    let mut fn_clause_inherited: Vec<crate::analysis::tasks::Inherited> = Vec::new();
    for &cb in &clause_bodies {
        // In the facts of a clause, a parameter of the clause also holds the
        // value `FnVal::Param` of `decls::clause_params`. It stands for the
        // values that the nodes that run the clause give, and the run of the
        // function has those values themselves. So R-KEPT-SOLE (plan stage
        // R0z Q01, `Handlers::run_values`) reads only the run of the
        // function.
        let run_values = std::mem::take(&mut hx.run_values);
        let n = emit_clause(
            &ClosureCx {
                a,
                p,
                sums,
                cycles: &cycles,
                seed: crate::analysis::State::new(),
                escapes: &[],
                task_ids: &task_ids_all,
            },
            &mut ClosureOut {
                tys: &mut tys,
                facts,
                roots: &mut roots,
                vars: &vars,
                holders: &mut holders,
                uniq: &mut uniq,
                table: &mut table,
                stored: &mut stored,
                runs: &mut closure_runs,
                escapes: &mut closure_escapes,
                w0314: &mut w0314,
                late: &mut closure_diags,
                task_ends: &mut task_end_list,
                task_frames: &mut task_frames,
                waits: &mut fn_waits,
                task_effects: &mut task_effects,
                turns: &mut fn_clause_turns,
            },
            (&mut hx, &frames, &splices),
            cb,
        );
        hx.run_values = run_values;
        let n = n.map_err(|e| unsupported(&e))?;
        clause_entries.push((cb, n.0));
        clause_stored.extend(n.1.into_iter().map(|x| (cb, x)));
        clause_hows.extend(crate::analysis::tasks::clause_tasks(
            n.3.iter().map(|(r, _)| r),
        ));
        runs.extend(n.3);
        fn_clause_at.extend((n.4).1 .0.into_iter().map(|x| (cb, x)));
        fn_clause_inherited.extend((n.4).1 .1);
        // A closure that the clause makes starts from the states of the
        // clause (plan stage F16).
        // A function value that the clause puts into a place of the function
        // can hold a parameter or a local of the clause (`fn keep(k) { g = ||
        // k() }`): the part `made` has their values too.
        made_in_clauses.join(&n.2);
        unions.insert(cb, n.2);
    }
    let escapes = hx.escapes.clone();
    // R-SEED-ORDER (stage RCODE-P1): the seeds of each closure at its emit.
    let mut seeded: Vec<(weft_ir::ClosureId, SeedSnap)> = Vec::new();
    for &cb in &closures {
        let unit = units.get(&cb).map_or(&[][..], Vec::as_slice);
        if let Some((c, _)) = p.closure_of(cb) {
            seeded.push((c, seed_snap(&hx, c)));
        }
        let (n, st, inner) = emit_closure(
            &ClosureCx {
                a,
                p,
                sums,
                cycles: &cycles,
                seed: site_seed(p, cb, &seed_sites, &site_states, &hx)
                    .or_else(|| {
                        p.closure_of(cb)
                            .and_then(|(_, d)| unions.get(&handlers::splice_root(p, d.maker)))
                            .cloned()
                    })
                    .unwrap_or_default(),
                escapes: &escapes,
                task_ids: &task_ids_all,
            },
            &mut ClosureOut {
                tys: &mut tys,
                facts,
                roots: &mut roots,
                vars: &vars,
                holders: &mut holders,
                uniq: &mut uniq,
                table: &mut table,
                stored: &mut stored,
                runs: &mut closure_runs,
                escapes: &mut closure_escapes,
                w0314: &mut w0314,
                late: &mut closure_diags,
                task_ends: &mut task_end_list,
                task_frames: &mut task_frames,
                waits: &mut fn_waits,
                task_effects: &mut task_effects,
                turns: &mut fn_clause_turns,
            },
            (cb, unit),
            &mut hx,
        )
        .map_err(|e| unsupported(&e))?;
        // A closure body that gives a new seed to a closure that is in the
        // facts already: that island has no run of the new value.
        if seeded.iter().any(|(c, snap)| seed_snap(&hx, *c) != *snap) {
            return Err(unsupported(&alpha::AlphaError::Later(SEED_ORDER)));
        }
        closure_entries.push((cb, n));
        unions.insert(cb, st);
        // The clauses inside the closure body: a closure that a clause makes
        // starts from the states of the clause.
        for c in inner {
            clause_entries.push((c.body, c.entry));
            clause_stored.extend(c.stored.into_iter().map(|x| (c.body, x)));
            unions.insert(c.body, c.union);
        }
    }
    hx.runs.append(&mut closure_runs);
    unowned_joins(p, facts, &hx, &mut task_end_list);
    templates::task_end_lends(facts, &task_end_list, &task_frames);
    templates::wait_task_places(facts, &hx.wait_tasks);
    templates::rest_places(facts, &hx.rest_tasks);
    templates::stopped_joins(facts, &hx.stopped_joins);
    facts.task_reads.sort();
    facts.task_reads.dedup();
    facts.task_writes.sort();
    facts.task_writes.dedup();
    // The tasks that run while the entry body runs a value of its interface
    // (`Run::during`, stage R0e fix): the places of each task are whole now.
    // The tasks that closure bodies of the component start (a closure that
    // the body runs starts a task in a scope of the body: part `tasks`) have
    // their places now. A value of the interface that runs as a task at the
    // same time sees their changes and reads (hole f04d of the R0z hole
    // report: `let k = || s.spawn(|| v.clear()); k(); s.spawn(|| f())`).
    if !fn_task_runs.is_empty() {
        fn_aparts.add_own(&hx.own_writes);
        task_hows = crate::analysis::tasks::task_hows(
            facts,
            &fn_task_runs,
            &fn_plain_at,
            &fn_task_with,
            &fn_aparts,
        );
    }
    crate::analysis::tasks::add_inner(&mut task_hows, &fn_inner_hows);
    crate::analysis::tasks::mark_self(&mut task_hows, &fn_unself);
    // A run of a value in a clause runs at the nodes that run the clause
    // (stage R0e fix 4: the callee runs the value in a clause of its own
    // handler while its task runs).
    let fn_clause_run_at = handlers::clause_run_at(p, &table, &hx, &fn_clause_at);
    // The values of the interface that clauses of local handlers run while
    // a task of the body runs (plan stage R0z Z9c-A, C1).
    let mut more = crate::analysis::tasks::clause_with(
        facts,
        &fn_task_runs,
        &handlers::clause_perform_run_at((p, &tys, &table), &hx, &fn_clause_at),
    );
    let mut code = handlers::clause_slot_code(
        (p, &tys, &table),
        facts,
        &hx,
        &fn_clause_at,
        &fn_waits.slots,
    );
    more.append(&mut code.with);
    crate::analysis::tasks::add_with(&mut task_hows, &fn_task_runs, &more);
    crate::analysis::tasks::add_places(&mut task_hows, &fn_task_runs, &code.places);
    fn_waits.slots.append(&mut code.slots);
    crate::analysis::tasks::add_waits(
        &mut task_hows,
        facts,
        &fn_task_runs,
        &fn_waits,
        &[],
        &perform_sites(&hx, facts, &table),
    );
    task_hows.append(&mut clause_hows);
    let fn_run_at: Vec<(u32, bool, weft_facts::NodeId)> =
        fn_run_at.into_iter().chain(fn_clause_run_at).collect();
    let fn_inherited: Vec<crate::analysis::tasks::Inherited> = fn_inherited
        .into_iter()
        .chain(fn_clause_inherited)
        .collect();
    let fn_during = crate::analysis::tasks::run_during(
        facts,
        &fn_run_at,
        &fn_inherited,
        &clause_task_ids(&hx.wait_tasks),
    );
    hx.stop_uses = handlers::stop_uses(p, &tys, sums, &table, &hx.runs);
    let late = handlers::project(
        &handlers::Tables {
            p,
            tys: &tys,
            roots: &roots,
            vars: &vars,
            table: &table,
        },
        facts,
        &hx,
    );
    hx.op_places.clause_changes = late.clause_changes();
    stored.extend(handlers::map_stored(
        &handlers::Tables {
            p,
            tys: &tys,
            roots: &roots,
            vars: &vars,
            table: &table,
        },
        facts,
        (&hx, &mut holders),
        clause_stored,
    ));
    // Each local with a root owns it, and the cell of a local that a closure
    // captures `ByRef` is owned by `C` of the local. The rows come before
    // `Holders::finish`, which gives the owner row of a local to each
    // version of the local: the root of the local holds the value of each
    // version (`owner(Rt, V)`, `spec/weft.dl`).
    owned_locals(facts, &roots, &vars);
    // The values that callees hold get the abort and the `multi` of their
    // call nodes (follow-up F20.2).
    let held = holders.held().to_vec();
    unset.finish(facts, &table);
    let slot_holds = holders.slot_holds(facts);
    let clause_holds = holders.clause_holds(facts);
    let lost_reads = handlers::clause_stale(
        &handlers::Tables {
            p,
            tys: &tys,
            roots: &roots,
            vars: &vars,
            table: &table,
        },
        facts,
        &hx,
        &clause_holds,
        &late,
    );
    let (parts, slots) = holders.finish(facts);
    let versions = (parts.iter().map(|x| &x.vars)).chain(slots.iter().map(|x| &x.vars));
    handlers::use_lost_reads(facts, &lost_reads, versions);
    hx.versions = parts
        .iter()
        .filter_map(|x| x.vars.first().map(|&v| (v, x.vars.clone())))
        .collect();
    let handled_entries = handled_entries(p, &comp, &table);
    let mut diags = stored_behind(p, &tys, facts, &roots, (entry, body), &stored);
    let own_bodies: Vec<weft_ir::BodyId> = std::iter::once(entry)
        .chain(comp.iter().copied().filter(|&b| {
            b != entry && p.closure_of(b).is_none() && alpha::unit_closure(p, b).is_none()
        }))
        .collect();
    diags.extend(kept_escapes(
        p,
        &tys,
        facts,
        &roots,
        &own_bodies,
        (&returns, &hx.clause_returns),
    ));
    diags.append(&mut closure_diags);
    // The run nodes of rule D, form 3 (plan stage R0z Q01), from the tables
    // of the last run of the analysis: the caller of the emit takes them.
    crate::analysis::clause::sink_kept(crate::analysis::clause::kept_nodes(p, &hx));
    let mut escapes = hx.escapes.clone();
    for e in closure_escapes {
        if !escapes
            .iter()
            .any(|x| crate::analysis::clause::Escape::same_report(x, &e))
        {
            escapes.push(e);
        }
    }
    diags.extend(checks::cap_escapes(p, &tys, &escapes));
    diags.extend(checks::w0314(&w0314));
    // The rest of the handled body at each `resume` of a clause: it needs
    // the owners of the roots.
    let rests = handlers::continuations(
        &handlers::Tables {
            p,
            tys: &tys,
            roots: &roots,
            vars: &vars,
            table: &table,
        },
        facts,
        &hx,
        &late,
    )
    .map_err(|e| unsupported(&e))?;
    // A `@ uniq` value is not `many` (`once_var`, as in the old lowering):
    // a `multi` resume would copy it (W0503).
    for (i, v) in facts.vars.iter_mut().enumerate() {
        let id = weft_facts::VarId(u32::try_from(i).unwrap_or(u32::MAX));
        v.flags.uniq = uniq.get(&id).copied().unwrap_or(false);
        v.flags.once |= v.flags.uniq;
    }
    not_many(p, &tys, &unions, &vars, facts);
    sim_blocks(p, &comp, &table, facts);
    if let Some(d) = a.decls.get(index) {
        decls::effect_names(&a.program, d.module, facts);
    }
    // The checks of a generic function item as a value (RR9, V081).
    let names = |f: weft_ir::FnId, j: u32| -> String {
        built
            .fns
            .iter()
            .find(|(_, g)| **g == f)
            .and_then(|(s, _)| a.program.fns.get(s.index()))
            .and_then(|def| def.sig.generics.get(j as usize).cloned())
            .unwrap_or_else(|| format!("T{j}"))
    };
    // The nodes that resume more than once only through a value of the
    // interface (`Em::run_multi` has one entry for each such row), and the
    // nodes of the values that a callee holds there.
    let mut runs_only: std::collections::BTreeSet<weft_facts::NodeId> =
        fn_run_multi.iter().copied().collect();
    let mut rest: std::collections::HashMap<weft_facts::NodeId, usize> =
        std::collections::HashMap::new();
    for &n in &fn_run_multi {
        *rest.entry(n).or_default() += 1;
    }
    for n in &facts.multi_at {
        match rest.get_mut(n) {
            Some(0) => {
                runs_only.remove(n);
            }
            Some(k) => *k -= 1,
            None => {}
        }
    }
    let like: Vec<weft_facts::NodeId> = held
        .iter()
        .filter(|(_, main)| runs_only.contains(main))
        .map(|&(a, _)| a)
        .collect();
    runs_only.extend(like);
    generic::copy_held(facts, &held);
    gret::copy_other(facts, &hx.gret_like);
    // The uses of the clauses after the moves of their run nodes (follow-up
    // F20.3, F20.4).
    handlers::late_uses(facts, &hx, &late);
    let tables = handlers::Tables {
        p,
        tys: &tys,
        roots: &roots,
        vars: &vars,
        table: &table,
    };
    handlers::replaced_refs(&tables, facts, &hx);
    handlers::frame_vars(&tables, facts, &hx);
    // The places that the body accesses after it runs a value of its
    // interface (`Run::rest`), with the effects of the clauses.
    let fn_after: Vec<(u32, bool, weft_facts::NodeId)> = fn_run_at
        .iter()
        .copied()
        .chain(fn_clause_at.iter().map(|&(_, x)| x))
        .collect();
    let fn_after = with_aborts(&table, fn_after);
    // The facts have the code of the clauses at the nodes that run them now
    // (hole hunt round 25): a change of a clause runs while a task of a value
    // runs, and a task that a clause starts runs while the body or the clause
    // runs a value. The clause has nodes of its own too.
    let mut fn_turn_at = fn_turn_at;
    fn_turn_at.extend(handlers::clause_turns(
        p,
        &table,
        &hx,
        facts,
        &fn_clause_turns,
    ));
    let fn_turns = crate::analysis::tasks::turns(facts, &fn_turn_at);
    let fn_aparts = fn_aparts.with_clauses(&hx.runs.iter().map(|r| r.node).collect());
    let more =
        crate::analysis::tasks::task_hows(facts, &fn_task_runs, &fn_plain_at, &[], &fn_aparts);
    crate::analysis::tasks::add_same(&mut task_hows, &more);
    let fn_during = crate::analysis::tasks::add_during(
        fn_during,
        crate::analysis::tasks::run_during(facts, &fn_after, &[], &clause_task_ids(&hx.wait_tasks)),
    );
    let fn_during = crate::analysis::tasks::places_after(
        facts,
        &fn_after,
        &fn_task_runs,
        &landings(p, &table),
        (&fn_run_lends, &copies(&table)),
        fn_during,
    );
    let fn_during = crate::analysis::tasks::add_during(fn_during, hx.given_up.clone());
    let fn_during = crate::analysis::tasks::add_during(
        fn_during,
        crate::analysis::tasks::given_values(
            facts,
            &fn_run_lends,
            &given_runs(&table, &hx.given_values, &fn_run_at),
        ),
    );
    // The places that the body changes while it holds a result of a value of
    // its interface (`Run::over`).
    let inner_uses = gret::inner_uses(&runs);
    let fn_during = crate::analysis::tasks::add_over(
        fn_during,
        gret::held_over(
            facts,
            &roots,
            (&fn_after, &returns),
            (&hx.gret_puts, &inner_uses, &table.instructions()),
        ),
    );
    let item_lost_at = generic::item_values(p, &tys, sums, &comp, &names, facts);
    // The runs whose results the body changes (issue #156).
    mark_ret_changed(
        &gret::changed_keys(facts, &roots, (&fn_run_reads, &fn_run_lends)),
        &mut runs,
    );
    // The part `held_results` (plan stage R0z GENERIC).
    // The closures and the clauses of the component run values of the
    // interface too (hole hunt round 29).
    let mut more: Vec<gret::RunAt> = hx.inner_run_at.clone();
    more.extend(handlers::clause_run_at(p, &table, &hx, &hx.inner_clause_at));
    // The body of a clause can hold the result itself: its own nodes.
    more.extend(fn_clause_at.iter().chain(&hx.inner_clause_at).map(|x| x.1));
    // A task that runs a value: the nodes where it starts and ends.
    let mut in_tasks: Vec<gret::RunAt> = Vec::new();
    for &(t, param, capture, _) in fn_task_runs.iter().chain(&hx.inner_task_runs) {
        let at = facts.spawned_at.iter().chain(&facts.joined_at);
        in_tasks.extend(at.filter(|x| x.0 == t).map(|x| (param, capture, x.1)));
    }
    // A `resume` runs each value that the rest of the handled body runs.
    rest_runs(&rests, &fn_run_at, &in_tasks, &mut more);
    // The parts `drops` and `holds` of a generic body.
    let found = if is_generic {
        let mut lost_at = caught_nodes(p, &table, facts);
        for (at, main) in &held {
            if lost_at.contains(main) {
                lost_at.insert(*at);
            }
        }
        lost_at.extend(hx.lost_at.iter().chain(&item_lost_at).copied());
        // The nodes that run a value of the interface.
        let mut at = hx.over_at.clone();
        at.extend(fn_run_at.iter().chain(&more).chain(&in_tasks));
        for i in fn_params(&tys, body) {
            at.extend(hx.any_run_at.iter().map(|&n| (i, false, n)));
        }
        generic::finish(facts, &lost_at, &hx.result_moves, (&at, &runs_only))
    } else {
        generic::Found::default()
    };
    let calls = table.instructions();
    let held_results = gret::finish(
        facts,
        &roots,
        (&fn_run_at, &returns),
        &gret::More {
            runs: &more,
            tasks: &in_tasks,
            inner_uses: &inner_uses,
            aparts: &fn_aparts,
            nodes: &calls,
            value_calls: &hx.value_calls,
        },
        (&hx.gret_puts, &hx.gret_up),
    );
    facts.normalize();
    // After the facts of the clauses: the escapes of their operations are in
    // the facts now.
    let fn_before = before_runs(
        facts,
        entry_node,
        &fn_run_at,
        &fn_before_at,
        &cap_nodes(&hx),
        &fn_before_in,
    );
    // After each new place: the texts are in the order of the places.
    if let Some(d) = a.decls.get(index) {
        decls::place_names(&a.program, d, p, &tys, &roots, facts);
    }
    let left = (&slot_holds, &return_nodes(&table, entry, body)[..]);
    let own_nodes = add_aborts(&table, &mut runs);
    kept_runs(facts, (p, &tys, &roots), &table, &mut hx, &mut runs, left);
    lost_runs(facts, (p, &tys, &roots), &mut hx.op_places, &mut runs);
    let stale = slot_holds.stale(
        facts,
        &return_nodes(&table, entry, body),
        &slot_changes(facts),
        &|_| false,
    );
    let stale_again = slot_holds.stale_again(
        facts,
        &[entry_node],
        &return_nodes(&table, entry, body),
        &slot_changes(facts),
    );
    let self_read = slot_holds.self_read(facts, entry_node, &facts.mutates_at, &hx.self_reads);
    // Before `call_pairs`: a call whose pair cannot go to the caller gets
    // its rows of W0312 here.
    let passed = crate::analysis::apply::passed_pairs(facts, &hx.passed_kept);
    let mut fn_kept = self_kept(facts, &fn_run_lends);
    fn_kept.extend(task_pairs(facts));
    fn_kept.extend(call_pairs(facts));
    fn_kept.extend(hx.inner_kept.iter().copied());
    fn_kept.extend(passed);
    let caller_kept = caller_pairs(facts, (p, &table), &mut roots, &hx);
    let fn_during =
        crate::analysis::tasks::add_over(fn_during, caller_over(facts, &roots, &caller_kept));
    let caller_reads = crate::analysis::apply::ops_give_refs(&tys)
        && !reads_caller(facts, &roots, &hx.caller_reads_at).is_empty();
    let late_reads = param_reads(p, &mut tys, (facts, &roots, entry));
    let waiting = Waiting {
        p,
        tys: &tys,
        at: &hx.runs,
    };
    fn_kept.extend(kept_by_reads(
        facts,
        &late_reads,
        &fn_run_lends,
        &waiting,
        (
            &waiting.ops(&hx.op_places.acts, &table),
            &mut hx.op_places.kept,
        ),
        &mut runs,
    ));
    one_value_pairs(p, &mut tys, (facts, &roots), &mut fn_kept);
    changed_first(facts, &table, &hx.runs, p, &mut hx.op_places, &runs);
    set_nodes(&mut runs, own_nodes);
    unsure_runs(
        facts,
        entry_node,
        &return_nodes(&table, entry, body),
        &abort_exit_nodes(&table, entry, body),
        &caught_nodes(p, &table, facts),
        &mut runs,
    );
    // The entry node of each clause names the capability of its handler in
    // its detail (`c3`), as the old lowering: a diagnostic finds the reads of
    // the clause from a node that performs through the capability.
    for &(cb, en) in &clause_entries {
        let Some(weft_ir::BodyKind::Clause(h, _)) = p.body(cb).map(|b| b.kind) else {
            continue;
        };
        if let (Some(&(_, c)), Some(n)) = (hx.ids.get(&h), facts.nodes.get_mut(en.index())) {
            n.detail = format!("c{}", c.0);
        }
    }
    let mut handler_caps: Vec<(weft_ir::HandlerId, weft_facts::CapId)> =
        hx.ids.iter().map(|(&h, &(_, c))| (h, c)).collect();
    for x in &hx.all_caps {
        if !handler_caps.contains(x) {
            handler_caps.push(*x);
        }
    }
    let cap_runs = std::mem::take(&mut hx.cap_runs);
    let row_refs = match &hx.row_refs {
        crate::analysis::summary::RowRefs::Unset => crate::analysis::summary::RowRefs::none(),
        x => x.clone(),
    };
    let row_bounds = flows::finish(saved_bounds);
    let perform_sites = perform_sites(&hx, facts, &table);
    Ok(Emitted {
        perform_sites,
        row_bounds,
        row_refs,
        drops: found.drops,
        holds: found.holds,
        lost: found.lost,
        forks: found.forks,
        relocates: found.relocates,
        copied: found.copied,
        held_over: found.held_over,
        held_results,
        diags,
        roots,
        table,
        vars,
        parts,
        slots,
        entry_node,
        tys,
        entry_nodes,
        closure_entries,
        clause_entries,
        handled_entries,
        aborts,
        runs,
        returns,
        stale,
        stale_again,
        self_read,
        code_multi,
        // A node of the body, of a handled body or of a clause of the body
        // (plan stage R0i-b): the closures of the component have handlers of
        // their own.
        code_unknown: code_unknown || hx.clause_unknown || !hx.unknown_runs_at.is_empty(),
        dup_args: hx.dup_args.clone(),
        op_places: hx.op_places.clone(),
        own_lends,
        value_lends,
        cap_given: hx.cap_given.clone(),
        row_only_at: hx.row_only_at.clone(),
        row_muts_at: hx.row_muts_at.clone(),
        // A node of a clause of the body too: the clause runs in a call of the
        // body (hole hunt round 82).
        caller_muts: !hx.caller_muts_at.is_empty(),
        caller_reads,
        made: unions.remove(&entry).map(|mut u| {
            u.join(&made_in_clauses);
            if let Some(l) = &last {
                u.join(l);
            }
            u
        }),
        closures: closure_sums,
        handler_caps,
        cap_runs,
        self_kept: fn_kept,
        caller_kept,
        joins,
        abort_joins,
        then_runs: fn_then,
        before_runs: fn_before,
        task_hows,
        run_during: fn_during,
        turns: fn_turns,
        code_opaque,
        task_effects,
        waits: fn_waits,
        wait_tasks: hx.wait_tasks,
    })
}

/// The ends of the tasks of the spawns that do not name their scope (stage
/// R0e): `joined_at` at each `ScopeWait` of the scope that the analysis
/// found (`Handlers::site_scopes`) and on its cleanup chain, and the node
/// after `ScopeWait` changes what the task writes (`task_ends`). The
/// template of `ScopeWait` ends the tasks that the analysis found before it;
/// a spawn in a closure body on a scope of the function comes later.
fn unowned_joins(
    p: &weft_ir::Program,
    facts: &mut FnFacts,
    hx: &crate::analysis::clause::Handlers,
    ends: &mut Vec<(weft_facts::TaskId, weft_facts::NodeId)>,
) {
    for (&site, &t) in &hx.task_ids {
        for &(k, n, next) in &hx.scope_waits {
            if !templates::site_in_scope(p, &hx.site_scopes, site, k) {
                continue;
            }
            if !facts.joined_at.contains(&(t, n)) {
                facts.joined_at.push((t, n));
            }
            if let Some(e) = next {
                if !ends.contains(&(t, e)) {
                    ends.push((t, e));
                }
            }
        }
        for &(k, n) in &hx.scope_unwinds {
            if templates::site_in_scope(p, &hx.site_scopes, site, k)
                && !facts.joined_at.contains(&(t, n))
            {
                facts.joined_at.push((t, n));
            }
        }
    }
}

/// The block of each `sim.run` of the bodies `comp` runs with the root
/// handlers of the simulation (`docs/ir.md` 5.30, plan stage F19): no
/// standard effect leaves a node of the closure body of the block, or of a
/// body inside it (`escapes_at`). The block is the closure that the
/// function argument of the call holds.
fn sim_blocks(
    p: &weft_ir::Program,
    comp: &[weft_ir::BodyId],
    table: &nodes::NodeTable,
    facts: &mut FnFacts,
) {
    let mut blocks: std::collections::BTreeSet<weft_ir::BodyId> = std::collections::BTreeSet::new();
    for &bid in comp {
        let Some(b) = p.body(bid) else {
            continue;
        };
        for blk in &b.blocks {
            let weft_ir::TermKind::Call {
                callee: weft_ir::Callee::Fn(f, _),
                args,
                ..
            } = &blk.term.kind
            else {
                continue;
            };
            if p.fns.get(f.index()).and_then(|d| d.intrinsic) != Some(weft_ir::Intrinsic::SimRun) {
                continue;
            }
            let locals: Vec<weft_ir::LocalId> = args
                .iter()
                .filter_map(|a| match a {
                    weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => {
                        Some(q.local)
                    }
                    _ => None,
                })
                .collect();
            for s in b.blocks.iter().flat_map(|x| &x.stmts) {
                if let weft_ir::StmtKind::Assign(
                    q,
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(c), _),
                ) = &s.kind
                {
                    if q.proj.is_empty() && locals.contains(&q.local) {
                        blocks.extend(p.closures.get(c.index()).map(|d| d.body));
                    }
                }
            }
        }
    }
    if blocks.is_empty() {
        return;
    }
    let inside = |mut b: weft_ir::BodyId| {
        for _ in 0..=p.bodies.len() {
            if blocks.contains(&b) {
                return true;
            }
            match p.body(b).and_then(|x| x.parent) {
                Some(up) => b = up,
                None => return false,
            }
        }
        false
    };
    let nodes: std::collections::BTreeSet<weft_facts::NodeId> = table
        .iter()
        .filter(|(k, _)| inside(k.body))
        .map(|(_, &n)| n)
        .collect();
    facts
        .escapes_at
        .retain(|(n, e)| !(nodes.contains(n) && crate::effects::is_std(e)));
}

/// The re-entry edges of stage R0k-c2 in the bodies `bodies` (body `root`
/// and the bodies that splice into it, or a clause body and the bodies that
/// splice into it): the abort edges of the `Copy` node of each node that
/// runs a clause that can wait at a `multi` operation of a handler of a
/// caller before its first `resume` (`nodes::NodeTable::copy_abort_edges`),
/// and the re-entry of each `handle` whose clause can wait there after a
/// `resume` (`nodes::NodeTable::post_row_edges`), from the `Return`s of
/// `root`.
#[allow(clippy::too_many_arguments)]
fn clause_row_edges(
    table: &mut nodes::NodeTable,
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    sums: &crate::analysis::Summaries,
    facts: &mut FnFacts,
    frames: &frames::Frames,
    root: weft_ir::BodyId,
    bodies: &[weft_ir::BodyId],
) {
    let mut runs = Vec::new();
    let mut handles = Vec::new();
    for &b in bodies {
        let Some(body) = p.body(b) else {
            continue;
        };
        for x in frames::row_multi_nodes(p, tys, sums, b) {
            let runs_clause = body
                .blocks
                .get(x.index())
                .is_some_and(|blk| frames::runs_row_clause(p, tys, sums, b, &blk.term.kind));
            if runs_clause {
                runs.push((b, x));
            }
        }
        handles.extend(
            frames::post_row_handles(p, tys, sums, b)
                .into_iter()
                .map(|x| (b, x)),
        );
    }
    table.copy_abort_edges(facts, frames, &runs);
    table.post_row_edges(p, facts, root, &handles);
}

/// The run nodes that the analysis found whose function values can resume
/// more than once (`clause::Handlers::dyn_rows`, plan stage F16) and that
/// are not in `known`. They go into `known`.
fn new_rows(
    hx: &crate::analysis::clause::Handlers,
    known: &mut std::collections::BTreeSet<(weft_ir::BodyId, weft_ir::BlockId)>,
) -> Vec<(weft_ir::BodyId, weft_ir::BlockId)> {
    let new: Vec<(weft_ir::BodyId, weft_ir::BlockId)> = hx
        .dyn_rows
        .iter()
        .filter(|k| !known.contains(k))
        .copied()
        .collect();
    known.extend(new.iter().copied());
    new
}

/// The places that the variables that are live after each node of `at`
/// point into (`points_into`). The liveness is the liveness of
/// `spec/weft.dl` (`live_in`, `live_out`), with the value that a variable
/// has before the node: a variable that the node binds again
/// (`rebound_at`) does not count there.
fn live_points(
    facts: &FnFacts,
    at: &std::collections::BTreeSet<weft_facts::NodeId>,
) -> std::collections::BTreeMap<weft_facts::NodeId, std::collections::BTreeSet<PlaceId>> {
    use std::collections::{BTreeMap, BTreeSet};
    let mut into: BTreeMap<weft_facts::VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(v, q) in &facts.points_into {
        into.entry(v).or_default().push(q);
    }
    // A function can have as many references as nodes, so a visit of a node
    // for one variable must cost little: the variables that point into the
    // same places have one number.
    let mut groups: BTreeMap<Vec<PlaceId>, usize> = BTreeMap::new();
    let mut group_of: BTreeMap<weft_facts::VarId, usize> = BTreeMap::new();
    for (v, mut places) in into {
        places.sort();
        places.dedup();
        let next = groups.len();
        group_of.insert(v, *groups.entry(places).or_insert(next));
    }
    let edges = facts.cfg_edge.iter();
    let nodes = edges
        .map(|&(a, b)| a.max(b))
        .chain(facts.uses.iter().map(|x| x.1))
        .chain(at.iter().copied());
    let count = nodes.map(|n| n.index() + 1).max().unwrap_or(0);
    let mut preds: Vec<Vec<weft_facts::NodeId>> = vec![Vec::new(); count];
    for &(a, b) in &facts.cfg_edge {
        if let Some(ps) = preds.get_mut(b.index()) {
            ps.push(a);
        }
    }
    let mut rebound: BTreeMap<weft_facts::VarId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(v, n) in &facts.rebound_at {
        rebound.entry(v).or_default().push(n);
    }
    let mut uses: BTreeMap<weft_facts::VarId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(v, n) in &facts.uses {
        if group_of.contains_key(&v) {
            uses.entry(v).or_default().push(n);
        }
    }
    // For each node of `at`: the numbers of the live variables.
    let mut live: Vec<Option<Vec<bool>>> = vec![None; count];
    for n in at {
        if let Some(x) = live.get_mut(n.index()) {
            *x = Some(vec![false; groups.len()]);
        }
    }
    // One walk back over the nodes for 64 variables: a bit for each. `next`
    // has the variables that are live before a node, `fresh` those that the
    // node binds again, `after` those that are live after it.
    let uses: Vec<_> = uses.into_iter().collect();
    for some in uses.chunks(64) {
        let (mut next, mut fresh) = (vec![0_u64; count], vec![0_u64; count]);
        let mut after = vec![0_u64; count];
        let mut work: BTreeSet<usize> = BTreeSet::new();
        for (k, (v, starts)) in some.iter().enumerate() {
            for n in rebound.get(v).into_iter().flatten() {
                if let Some(x) = fresh.get_mut(n.index()) {
                    *x |= 1 << k;
                }
            }
            for n in starts {
                if let Some(x) = next.get_mut(n.index()) {
                    *x |= 1 << k;
                    work.insert(n.index());
                }
            }
        }
        // The last node first: most edges go to a later node.
        while let Some(q) = work.pop_last() {
            let here = next.get(q).copied().unwrap_or(0);
            for p in preds.get(q).into_iter().flatten().map(|p| p.index()) {
                // `live_out(v, p)`, with the value that `v` has before the
                // node (no `rebound_at` of `v` at the node).
                let out = here & !fresh.get(p).copied().unwrap_or(0);
                if let Some(x) = after.get_mut(p) {
                    *x |= out;
                }
                if let Some(x) = next.get_mut(p).filter(|x| out & !**x != 0) {
                    *x |= out;
                    work.insert(p);
                }
            }
        }
        for n in at {
            let bits = after.get(n.index()).copied().unwrap_or(0);
            let Some(Some(on)) = live.get_mut(n.index()).filter(|_| bits != 0) else {
                continue;
            };
            for (k, (v, _)) in some.iter().enumerate() {
                let group = group_of.get(v).filter(|_| bits >> k & 1 == 1);
                if let Some(x) = group.and_then(|&g| on.get_mut(g)) {
                    *x = true;
                }
            }
        }
    }
    let mut kept: BTreeMap<weft_facts::NodeId, BTreeSet<PlaceId>> = BTreeMap::new();
    for n in at {
        let here = live.get(n.index()).and_then(Option::as_ref);
        let on = |g: usize| here.is_some_and(|x| x.get(g) == Some(&true));
        let places: BTreeSet<PlaceId> = groups
            .iter()
            .filter(|x| on(*x.1))
            .flat_map(|x| x.0.iter().copied())
            .collect();
        if !places.is_empty() {
            kept.insert(*n, places);
        }
    }
    kept
}

/// The places that a path from each node of `at` reads (`reads_at`) before
/// it gives them a new value.
///
/// Only the places that a caller, or the site of a clause, can move a part
/// of: no place of a local of the body, and no place of an `rc` group.
fn read_after(
    facts: &FnFacts,
    roots: &alpha::Roots,
    at: &std::collections::BTreeSet<weft_facts::NodeId>,
) -> std::collections::BTreeMap<weft_facts::NodeId, std::collections::BTreeSet<PlaceId>> {
    use std::collections::{BTreeMap, BTreeSet};
    let mut reads: BTreeMap<PlaceId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(n, q) in &facts.reads_at {
        let own = matches!(
            roots.role(facts.place(q).root),
            None | Some(alpha::Role::Local(_) | alpha::Role::Cell(_) | alpha::Role::Group)
        );
        if !own {
            reads.entry(q).or_default().push(n);
        }
    }
    let mut out: BTreeMap<weft_facts::NodeId, BTreeSet<PlaceId>> = BTreeMap::new();
    if reads.is_empty() {
        return out;
    }
    let mut preds: BTreeMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(a, b) in &facts.cfg_edge {
        preds.entry(b).or_default().push(a);
    }
    let mut writes: BTreeMap<weft_facts::NodeId, Vec<PlaceId>> = BTreeMap::new();
    for &(n, q) in &facts.mutates_at {
        writes.entry(n).or_default().push(q);
    }
    for (q, starts) in reads {
        let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
        let mut work = starts;
        while let Some(n) = work.pop() {
            for &p in preds.get(&n).into_iter().flatten() {
                if !seen.insert(p) {
                    continue;
                }
                if at.contains(&p) {
                    out.entry(p).or_default().insert(q);
                }
                let mut new = writes.get(&p).into_iter().flatten();
                if !new.any(|&w| handlers::at_or_below(facts, q, w)) {
                    work.push(p);
                }
            }
        }
    }
    out
}

/// Sets `RunOf::ret_changed`, `RunOf::ret_deep` and `RunOf::ret_read` of each
/// run of a key of `keys` (issue #156).
fn mark_ret_changed(keys: &gret::RetKeys, runs: &mut [(crate::analysis::transfer::RunOf, bool)]) {
    for (r, _) in runs.iter_mut() {
        let key = (r.param, r.capture);
        r.ret_changed |= keys.changed.contains(&key);
        r.ret_deep |= keys.deep.contains(&key);
        r.ret_read |= keys.read.contains(&key);
    }
}

/// An operation ([`Waiting::ops`]): the node, the effect, and the nodes that
/// run the clauses around it.
type Op<'b, 'a> = (
    weft_facts::NodeId,
    &'b str,
    std::collections::BTreeSet<(weft_facts::NodeId, &'a str)>,
);

/// The rows of `raw` at each node of their calls.
///
/// The rows name the `Main` node of a call. A value that the callee runs
/// late performs at the `Ret` node (`escapes_at`), and the call waits there.
fn waits_of_calls(
    mut raw: crate::analysis::tasks::WaitRaw,
    table: &nodes::NodeTable,
) -> crate::analysis::tasks::WaitRaw {
    let mains = raw.places.iter().map(|r| r.0);
    let mains = mains.chain(raw.starts.iter().map(|r| r.0)).collect();
    let (mut places, mut starts, mut slots) = (Vec::new(), Vec::new(), Vec::new());
    for (n, ms) in handlers::call_nodes(table, &mains) {
        if mains.contains(&n) {
            continue;
        }
        let of_call = |m: weft_facts::NodeId| ms.contains(&m);
        for (_, e, q, w) in raw.places.iter().filter(|r| of_call(r.0)) {
            places.push((n, e.clone(), *q, *w));
        }
        for &(_, t, callee) in raw.starts.iter().filter(|r| of_call(r.0)) {
            starts.push((n, t, callee));
        }
        for (_, t, e) in raw.slots.iter().filter(|r| of_call(r.0)) {
            slots.push((n, *t, e.clone()));
        }
    }
    raw.places.extend(places);
    raw.starts.extend(starts);
    raw.slots.extend(slots);
    raw
}

/// The clauses that the code of body `b` is in: a handled body and a scope
/// body run in the frame of their site.
fn clauses_around(p: &weft_ir::Program, b: weft_ir::BodyId) -> Vec<weft_ir::BodyId> {
    let mut out = Vec::new();
    let mut next = Some(b);
    while let Some(b) = next {
        let Some(body) = p.body(b) else {
            break;
        };
        if matches!(body.kind, weft_ir::BodyKind::Clause(..)) {
            out.push(b);
        }
        next = body.parent.filter(|_| body.kind.has_upvars());
    }
    out
}

/// The runs of `at` that run a clause around body `b`, also through the
/// clause of an outer handler that performs the operation of the clause.
fn clause_runs<'a>(
    p: &weft_ir::Program,
    at: &'a [crate::analysis::clause::ClauseRun],
    b: weft_ir::BodyId,
) -> Vec<&'a crate::analysis::clause::ClauseRun> {
    let mut out = Vec::new();
    let mut done = std::collections::BTreeSet::new();
    let mut work = clauses_around(p, b);
    while let Some(c) = work.pop() {
        if !done.insert(c) {
            continue;
        }
        for r in at.iter().filter(|r| r.clause == c) {
            out.push(r);
            work.extend(clauses_around(p, r.at));
        }
    }
    out
}

/// The clause runs of a component, with the bodies around each clause.
struct Waiting<'a> {
    p: &'a weft_ir::Program,
    tys: &'a weft_ir::ty::TyTable,
    at: &'a [crate::analysis::clause::ClauseRun],
}

impl Waiting<'_> {
    /// The nodes that run a clause around body `b`, each with the identity
    /// of its effect; also through the clause of an outer handler that
    /// performs the operation of the clause.
    ///
    /// The nodes of a clause have no edge to the code that waits at the
    /// perform. So the references that this code keeps across a run in the
    /// clause are the references that are live after these nodes.
    fn nodes(&self, b: weft_ir::BodyId) -> std::collections::BTreeSet<(weft_facts::NodeId, &str)> {
        clause_runs(self.p, self.at, b)
            .into_iter()
            .map(|r| {
                let effect = self
                    .p
                    .handlers
                    .get(r.handler.index())
                    .and_then(|h| self.tys.effects().get(h.effect.index()));
                (r.node, effect.map_or("", |e| e.identity.as_str()))
            })
            .collect()
    }

    /// Each operation of `acts` (the node and the effect), with the nodes
    /// that run the clauses around it ([`Self::nodes`]).
    fn ops<'b>(
        &self,
        acts: &'b [(weft_facts::NodeId, String)],
        table: &nodes::NodeTable,
    ) -> Vec<Op<'b, '_>> {
        use std::collections::{BTreeMap, BTreeSet};
        if acts.is_empty() {
            return Vec::new();
        }
        let body_of: BTreeMap<weft_facts::NodeId, weft_ir::BodyId> =
            table.iter().map(|(k, &n)| (n, k.body)).collect();
        let all: BTreeSet<(weft_facts::NodeId, &str)> =
            acts.iter().map(|(n, e)| (*n, e.as_str())).collect();
        all.into_iter()
            .map(|(n, e)| {
                let around = body_of.get(&n).map(|&b| self.nodes(b));
                (n, e, around.unwrap_or_default())
            })
            .collect()
    }
}

/// True if place `q` is in a frame that a `resume` of the handler with the
/// handled body `hb` copies: a local of the handled body, or a callee frame.
fn in_copied_frames(
    p: &weft_ir::Program,
    (facts, roots): (&FnFacts, &alpha::Roots),
    hb: Option<weft_ir::BodyId>,
    q: PlaceId,
) -> bool {
    match roots.role(facts.place(q).root) {
        Some(alpha::Role::Frame(_)) => true,
        Some(alpha::Role::Local(k) | alpha::Role::Cell(k)) => {
            hb.is_some_and(|hb| crate::analysis::clause::inside_or_made(p, k.0, hb))
        }
        _ => false,
    }
}

/// The places that the references of the body keep across each run of
/// `runs` (`RunOf::kept`, stage ALIASRUN): what each variable that is live
/// after a node of the run points into (`points_into`). The liveness is the
/// liveness of `spec/weft.dl` (`live_in`, `live_out`): a variable is live
/// after a node if a path from the node reaches a use of it with no
/// `rebound_at` of it before the use.
///
/// A run in a clause ([`Waiting`]) also happens while the code that performs
/// the operation waits: the code of the body, and a callee that performs
/// (`OpNodes::kept`).
///
/// The operations that a handler of a caller handles are such runs too:
/// their places go to `OpNodes::kept` with the effect of the operation.
///
/// A reference parameter of a clause points into the places of the arguments
/// of its operation (`handlers::argument_places`).
///
/// A reference that the body leaves in a heap slot at its `Return` is live
/// for the caller: the runs before that keep it too (`slots`, with the
/// `Return` nodes, hole hunt round 19).
fn kept_runs(
    facts: &mut FnFacts,
    (p, tys, roots): (&weft_ir::Program, &weft_ir::ty::TyTable, &alpha::Roots),
    table: &nodes::NodeTable,
    hx: &mut crate::analysis::clause::Handlers,
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
    (slots, returns): (&holders::SlotHolds, &[weft_facts::NodeId]),
) {
    use std::collections::{BTreeMap, BTreeSet};
    // A run in a task of the body runs while the task can run: at the
    // spawn node and at each node where the task is active (`active` of
    // `spec/weft.dl`: up to a node that joins it).
    let mut succs: BTreeMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(a, b) in &facts.cfg_edge {
        succs.entry(a).or_default().push(b);
    }
    let joins: BTreeSet<(weft_facts::TaskId, weft_facts::NodeId)> =
        facts.joined_at.iter().copied().collect();
    for (r, _) in runs.iter_mut() {
        let Some(t) = r.task_id else {
            continue;
        };
        let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
        let mut work: Vec<weft_facts::NodeId> = Vec::new();
        for &(u, p) in &facts.spawned_at {
            if u == t {
                r.nodes.push(p);
                work.push(p);
            }
        }
        while let Some(p) = work.pop() {
            for &q in succs.get(&p).into_iter().flatten() {
                if seen.insert(q) {
                    r.nodes.push(q);
                    if !joins.contains(&(t, q)) {
                        work.push(q);
                    }
                }
            }
        }
        r.nodes.sort();
        r.nodes.dedup();
    }
    let waiting = Waiting {
        p,
        tys,
        at: &hx.runs,
    };
    let performs: Vec<BTreeSet<(weft_facts::NodeId, &str)>> =
        runs.iter().map(|(r, _)| waiting.nodes(r.body)).collect();
    let ops = waiting.ops(&hx.op_places.acts, table);
    let at: BTreeSet<weft_facts::NodeId> = runs
        .iter()
        .flat_map(|(r, _)| r.nodes.iter().copied())
        .chain(performs.iter().flatten().map(|x| x.0))
        .chain(ops.iter().map(|x| x.0))
        .chain(ops.iter().flat_map(|x| x.2.iter().map(|y| y.0)))
        .collect();
    if at.is_empty() {
        return;
    }
    let calls = table.instructions();
    let mut kept = live_points(facts, &at);
    for (n, ps) in slots.left(facts, returns, &at) {
        kept.entry(n).or_default().extend(ps);
    }
    let mut args: BTreeMap<PlaceId, BTreeSet<PlaceId>> = BTreeMap::new();
    let mut arg_places = |facts: &mut FnFacts, q: PlaceId| {
        args.entry(q)
            .or_insert_with(|| handlers::argument_places(facts, roots, (hx, &calls), q))
            .clone()
    };
    for all in kept.values_mut() {
        let more: Vec<PlaceId> = all.iter().flat_map(|&q| arg_places(facts, q)).collect();
        all.extend(more);
    }
    let mut read = if ops.is_empty() {
        BTreeMap::new()
    } else {
        read_after(facts, roots, &at)
    };
    for all in read.values_mut() {
        let more: Vec<PlaceId> = all.iter().flat_map(|&q| arg_places(facts, q)).collect();
        all.extend(more);
    }
    let mut site = |rows: &[(weft_facts::NodeId, String, PlaceId)]| {
        let mut out = Vec::new();
        for (n, e, q) in rows {
            let at = arg_places(facts, *q);
            out.extend(at.into_iter().map(|x| (*n, e.clone(), x)));
        }
        out
    };
    let (more_kept, more_read) = (site(&hx.op_places.kept), site(&hx.op_places.read));
    hx.op_places.kept.extend(more_kept);
    hx.op_places.read.extend(more_read);
    let facts = &*facts;
    // A change of the body at the node (a lend of the places that it gives
    // to the run) that makes the reference invalid is W0301 in the body
    // already: such a place is not kept for a caller.
    let mut own: BTreeMap<weft_facts::NodeId, Vec<PlaceId>> = BTreeMap::new();
    for &(n, m) in facts.lends_mut.iter().chain(&facts.mutates_at) {
        if at.contains(&n) {
            own.entry(n).or_default().push(m);
        }
    }
    let own_of = |ns: &[weft_facts::NodeId]| -> Vec<PlaceId> {
        ns.iter()
            .flat_map(|n| own.get(n).into_iter().flatten().copied())
            .collect()
    };
    // The callee of the node of a perform waits too.
    let of_callee = |rows: &[(weft_facts::NodeId, String, PlaceId)],
                     performs: &BTreeSet<(weft_facts::NodeId, &str)>|
     -> BTreeSet<PlaceId> {
        rows.iter()
            .filter(|(n, e, _)| performs.iter().any(|x| x.1 == e && calls.same(x.0, *n)))
            .map(|x| x.2)
            .collect()
    };
    // The places that the nodes `first` of one step of the body keep, and
    // those of each perform around it. Each perform is a step of its own: a
    // change there says nothing of the others.
    let places = |first: &[weft_facts::NodeId], performs: &BTreeSet<(weft_facts::NodeId, &str)>| {
        let mut out: BTreeSet<PlaceId> = BTreeSet::new();
        let steps = std::iter::once(first.to_vec()).chain(performs.iter().map(|x| vec![x.0]));
        for step in steps {
            let mine = own_of(&step);
            let live = step.iter().filter_map(|n| kept.get(n)).flatten().copied();
            out.extend(live.filter(|&q| {
                !mine
                    .iter()
                    .any(|&m| crate::analysis::apply::may_invalidate(facts, m, q))
            }));
        }
        out.extend(of_callee(&hx.op_places.kept, performs));
        out
    };
    let mut kept_ops = Vec::new();
    let mut read_ops = Vec::new();
    for (n, e, performs) in &ops {
        for q in places(&[*n], performs) {
            kept_ops.push((*n, (*e).to_owned(), q));
        }
        let steps = std::iter::once(n).chain(performs.iter().map(|x| &x.0));
        let mut all = of_callee(&hx.op_places.read, performs);
        all.extend(steps.filter_map(|n| read.get(n)).flatten());
        read_ops.extend(all.into_iter().map(|q| (*n, (*e).to_owned(), q)));
    }
    for ((r, _), performs) in runs.iter_mut().zip(&performs) {
        let mut all: BTreeSet<PlaceId> = places(&r.nodes, performs);
        all.extend(r.kept.iter().copied());
        r.kept = all.into_iter().collect();
    }
    hx.op_places.kept.extend(kept_ops);
    hx.op_places.kept.sort();
    hx.op_places.kept.dedup();
    hx.op_places.read.extend(read_ops);
    hx.op_places.read.sort();
    hx.op_places.read.dedup();
}

/// Gives each local with a root, and each cell of a local that a closure
/// captures `ByRef`, its `owner` row.
fn owned_locals(facts: &mut FnFacts, roots: &alpha::Roots, vars: &vars::Vars) {
    let locals = roots
        .local_roots()
        .filter_map(|(k, r)| vars.get(&vars::VarKey::S(k.0, k.1)).map(|v| (r, v)));
    let cells = roots
        .cell_roots()
        .filter_map(|(k, r)| vars.get(&vars::VarKey::C(k.0, k.1)).map(|v| (r, v)));
    facts.owner.extend(locals.chain(cells));
}

/// The changes of a body that can make a reference in a heap slot invalid:
/// its own changes, and those of code that it does not know.
fn slot_changes(facts: &FnFacts) -> Vec<(weft_facts::NodeId, PlaceId)> {
    let changes = facts.mutates_at.iter().chain(&facts.lends_mut);
    let released = facts.releases_at.iter();
    let moved = facts.moved_part.iter().map(|&(p, n)| (n, p));
    changes.chain(released).copied().chain(moved).collect()
}

/// The places that the body gives to a run of `runs` and that can be gone at
/// a later run (`RunOf::lost`).
///
/// A value of the interface can keep a reference that a run gives it. The
/// body does not see that reference, so W0301 does not find its use at the
/// later run. A place is gone at a node after a change that makes a
/// reference into it invalid, or after a node that frees it. The change that
/// a run itself can do through its argument (`lends_mut` of the run) does
/// not count: the caller knows the value and its changes.
///
/// The nodes of one call are one step: the part `runs` of its callee says
/// what is gone between the runs of that callee.
///
/// The operations that a handler of a caller handles (`ops`) are such runs
/// too: the clause can keep what it gets.
///
/// The value can also keep a reference into a part of the place that it gets
/// (`|x| s = &x[0]`). So a change of a local of the body counts too if a part
/// of the local can move or go away (`has_unstable_parts`, hole hunt round
/// 26). A caller sees a change of its own places itself.
fn lost_runs(
    facts: &FnFacts,
    (p, tys, roots): (&weft_ir::Program, &weft_ir::ty::TyTable, &alpha::Roots),
    ops: &mut crate::analysis::clause::OpNodes,
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
) {
    use std::collections::{BTreeMap, BTreeSet};
    let given: Vec<(BTreeSet<weft_facts::NodeId>, BTreeSet<PlaceId>)> = runs
        .iter()
        .map(|(r, _)| {
            (
                r.nodes.iter().copied().collect(),
                r.places.iter().chain(&r.deep).copied().collect(),
            )
        })
        .chain(
            ops.at
                .iter()
                .map(|(n, ps)| (BTreeSet::from([*n]), ps.iter().copied().collect())),
        )
        .collect();
    if given.iter().all(|(ns, ps)| ns.is_empty() || ps.is_empty()) {
        return;
    }
    let mut succs: BTreeMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(a, b) in &facts.cfg_edge {
        succs.entry(a).or_default().push(b);
    }
    // The nodes after the nodes `from` on a path, and not `from` itself if
    // no path goes back to it.
    let after = |from: &BTreeSet<weft_facts::NodeId>| {
        let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
        let mut work: Vec<weft_facts::NodeId> = from.iter().copied().collect();
        while let Some(p) = work.pop() {
            for &q in succs.get(&p).into_iter().flatten() {
                if seen.insert(q) {
                    work.push(q);
                }
            }
        }
        seen
    };
    let run_nodes: BTreeSet<weft_facts::NodeId> = given
        .iter()
        .flat_map(|(ns, _)| ns.iter().copied())
        .collect();
    let changes: Vec<(weft_facts::NodeId, PlaceId)> = facts
        .mutates_at
        .iter()
        .chain(
            facts
                .lends_mut
                .iter()
                .filter(|(n, _)| !run_nodes.contains(n)),
        )
        .copied()
        .collect();
    let owned: BTreeMap<weft_facts::VarId, Vec<PlaceId>> = {
        let mut m: BTreeMap<weft_facts::VarId, Vec<PlaceId>> = BTreeMap::new();
        for &(p, v) in &facts.owner {
            m.entry(v).or_default().push(p);
        }
        m
    };
    let frees: Vec<(weft_facts::NodeId, PlaceId)> = facts
        .moved_at
        .iter()
        .chain(&facts.scope_end)
        .flat_map(|&(v, n)| owned.get(&v).into_iter().flatten().map(move |&p| (n, p)))
        .chain(facts.moved_part.iter().map(|&(p, n)| (n, p)))
        .chain(facts.releases_at.iter().copied())
        .collect();
    // The places of a run that are, or are in, a local with parts that a
    // change of the local can move.
    let parts: BTreeSet<PlaceId> = given
        .iter()
        .flat_map(|(_, ps)| ps.iter().copied())
        .filter(|&q| {
            let root = facts.place(q).root;
            matches!(
                roots.role(root),
                Some(alpha::Role::Local(_) | alpha::Role::Cell(_))
            ) && roots
                .root_ty(p, root)
                .is_none_or(|t| has_unstable_parts(tys, t, 0))
        })
        .collect();
    let mut lost: Vec<BTreeSet<PlaceId>> = vec![BTreeSet::new(); given.len()];
    // One walk for the runs of one call.
    let mut steps: BTreeMap<&BTreeSet<weft_facts::NodeId>, BTreeSet<PlaceId>> = BTreeMap::new();
    for (ns, ps) in &given {
        steps.entry(ns).or_default().extend(ps.iter().copied());
    }
    for (ns, ps) in steps {
        let mut from = after(ns);
        from.extend(ns.iter().copied());
        for q in ps {
            let gone: BTreeSet<weft_facts::NodeId> = changes
                .iter()
                .filter(|&&(n, m)| {
                    from.contains(&n)
                        && (crate::analysis::apply::may_invalidate(facts, m, q)
                            || (parts.contains(&q)
                                && crate::analysis::apply::may_free(facts, m, q)))
                })
                .chain(frees.iter().filter(|&&(n, m)| {
                    from.contains(&n) && crate::analysis::apply::may_free(facts, m, q)
                }))
                .map(|&(n, _)| n)
                .collect();
            if gone.is_empty() {
                continue;
            }
            // A run at a node of the same call is a later run only if a path
            // leaves the call and comes back.
            let next = after(&gone);
            let out: BTreeSet<weft_facts::NodeId> = next.difference(ns).copied().collect();
            let back = after(&out);
            for ((other, _), lost) in given.iter().zip(&mut lost) {
                let later = if other.is_disjoint(ns) {
                    other.iter().any(|n| next.contains(n) || gone.contains(n))
                } else {
                    other.iter().any(|n| back.contains(n))
                };
                if later {
                    lost.insert(q);
                }
            }
        }
    }
    ops.lost
        .extend(lost.split_off(runs.len()).into_iter().flatten());
    ops.lost.sort();
    ops.lost.dedup();
    for ((r, _), more) in runs.iter_mut().zip(lost) {
        for q in more {
            if !r.lost.contains(&q) {
                r.lost.push(q);
            }
        }
        r.lost.sort();
    }
}

/// True if a value of type `t` can have a part that a change of the value
/// moves or frees (an unstable step: an element of a list, the data of a
/// variant). What a reference points into is no part.
fn has_unstable_parts(tys: &weft_ir::ty::TyTable, t: weft_ir::TyId, depth: usize) -> bool {
    use weft_ir::{ty::AdtKind, Ty};
    if depth > 16 {
        return true;
    }
    match tys.try_get(t) {
        Some(Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_) | Ty::Ref(_) | Ty::Fn(_)) => false,
        Some(Ty::Tuple(ts)) => ts.iter().any(|&x| has_unstable_parts(tys, x, depth + 1)),
        Some(Ty::Adt(a, _)) => match tys.adts().get(a.index()).map(|d| &d.kind) {
            Some(AdtKind::Struct(fs)) => {
                fs.iter().any(|f| has_unstable_parts(tys, f.ty, depth + 1))
            }
            _ => true,
        },
        _ => true,
    }
}

/// What the body changes before an operation of a handler of a caller or a
/// run of a value of its interface (`OpNodes::before`, `run_first` and
/// `op_first`).
///
/// The code that then runs can read a reference that the caller keeps, and
/// the body does not see that reference. The nodes of one call are one step,
/// as in [`lost_runs`]: `OpNodes::first` says what its callee changes before
/// its own operations and runs.
///
/// The nodes of a clause of a local handler have no edge to the code after
/// the perform. So a run or a change in a clause is also at the nodes of
/// `at` that run the clause ([`clause_runs`]).
fn changed_first(
    facts: &FnFacts,
    table: &nodes::NodeTable,
    at: &[crate::analysis::clause::ClauseRun],
    p: &weft_ir::Program,
    ops: &mut crate::analysis::clause::OpNodes,
    runs: &[(crate::analysis::transfer::RunOf, bool)],
) {
    use std::collections::{BTreeMap, BTreeSet};
    use weft_facts::NodeId;
    // The nodes of each step that runs code of a caller.
    let run_steps: Vec<BTreeSet<NodeId>> = runs
        .iter()
        .map(|(r, _)| r.nodes.iter().copied().collect())
        .collect();
    let op_steps: Vec<BTreeSet<NodeId>> =
        ops.at.iter().map(|&(n, _)| BTreeSet::from([n])).collect();
    if run_steps.is_empty() && op_steps.is_empty() {
        return;
    }
    let sites = clause_sites(p, table, at);
    let sites_of = |n: NodeId| sites.get(&n).into_iter().flatten().copied();
    let site_steps: BTreeSet<NodeId> = run_steps
        .iter()
        .chain(&op_steps)
        .flatten()
        .flat_map(|&n| sites_of(n))
        .collect();
    let mut succs: BTreeMap<NodeId, Vec<NodeId>> = BTreeMap::new();
    let mut preds: BTreeMap<NodeId, Vec<NodeId>> = BTreeMap::new();
    for &(a, b) in &facts.cfg_edge {
        succs.entry(a).or_default().push(b);
        preds.entry(b).or_default().push(a);
    }
    // The nodes of the steps, and the other nodes of the step of each one.
    let mut step_of: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    for step in run_steps.iter().chain(&op_steps) {
        for &n in step {
            step_of.entry(n).or_default().extend(step.iter().copied());
        }
    }
    let run_nodes: BTreeSet<NodeId> = step_of.keys().copied().collect();
    for n in site_steps {
        step_of.entry(n).or_default().insert(n);
    }
    // The nodes with a path of one edge or more to a step.
    let mut leads: BTreeSet<NodeId> = BTreeSet::new();
    let mut work: Vec<NodeId> = step_of.keys().copied().collect();
    while let Some(n) = work.pop() {
        for &p in preds.get(&n).into_iter().flatten() {
            if leads.insert(p) {
                work.push(p);
            }
        }
    }
    // True if a step can come after node `n`. For a node of a step: another
    // step, or the same one again after a path that leaves it.
    let mut known: BTreeMap<NodeId, bool> = BTreeMap::new();
    let mut later = |n: NodeId| -> bool {
        if !leads.contains(&n) {
            return false;
        }
        let Some(own) = step_of.get(&n) else {
            return true;
        };
        *known.entry(n).or_insert_with(|| {
            let mut seen: BTreeSet<(NodeId, bool)> = BTreeSet::new();
            let mut work = vec![(n, false)];
            while let Some((x, left)) = work.pop() {
                for &y in succs.get(&x).into_iter().flatten() {
                    let left = left || !own.contains(&y);
                    if left && step_of.contains_key(&y) {
                        return true;
                    }
                    if leads.contains(&y) && seen.insert((y, left)) {
                        work.push((y, left));
                    }
                }
            }
            false
        })
    };
    let mut later = |n: NodeId| later(n) || sites_of(n).any(&mut later);
    let mut before: BTreeSet<PlaceId> = BTreeSet::new();
    // What a run or an operation can change through its argument
    // (`lends_mut` at its node) is in `run_first` and `op_first`: the caller
    // knows what its value or its clause changes.
    let mut changes: Vec<(NodeId, PlaceId)> = facts
        .mutates_at
        .iter()
        .chain(
            facts
                .lends_mut
                .iter()
                .filter(|(n, _)| !run_nodes.contains(n)),
        )
        .chain(&facts.releases_at)
        .copied()
        .chain(facts.moved_part.iter().map(|&(p, n)| (n, p)))
        .collect();
    let mut owned: BTreeMap<weft_facts::VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(p, v) in &facts.owner {
        owned.entry(v).or_default().push(p);
    }
    for &(v, n) in &facts.moved_at {
        changes.extend(owned.get(&v).into_iter().flatten().map(|&p| (n, p)));
    }
    let mut run_first: BTreeSet<NodeId> = BTreeSet::new();
    for f in &ops.first {
        before.extend(f.before.iter().copied());
        ops.run_first |= f.run_first;
        ops.op_first.extend(f.op_first.iter().cloned());
        if f.run_first {
            run_first.insert(f.node);
        }
    }
    let calls = handlers::call_nodes(table, &run_first);
    let runs = ops
        .run_changes
        .iter()
        .filter(|(n, _)| calls.contains_key(n));
    before.extend(runs.chain(&ops.clause_changes).map(|&(_, p)| p));
    for (n, p) in changes {
        if later(n) {
            before.insert(p);
        }
    }
    ops.run_first |= run_steps.iter().flatten().any(|&n| later(n));
    for (n, e) in &ops.acts {
        if !ops.op_first.contains(e) && later(*n) {
            ops.op_first.insert(e.clone());
        }
    }
    ops.before = before.into_iter().collect();
}

/// The values of the interface (the parameter, or a capture with true) whose
/// runs `run_at` are at the calls of `given`.
fn given_runs<'a>(
    table: &nodes::NodeTable,
    given: &'a [crate::analysis::tasks::GivenValue],
    run_at: &[(u32, bool, weft_facts::NodeId)],
) -> Vec<(u32, bool, &'a crate::analysis::tasks::GivenValue)> {
    let mains = given.iter().map(|g| g.main).collect();
    let calls = handlers::call_nodes(table, &mains);
    let mut out = Vec::new();
    for &(param, capture, n) in run_at {
        let at = calls.get(&n).map_or(&[][..], Vec::as_slice);
        let here = given.iter().filter(|g| at.contains(&g.main));
        out.extend(here.map(|g| (param, capture, g)));
    }
    out
}

/// The nodes that run the clauses around each node of a clause
/// ([`clause_runs`]).
fn clause_sites(
    p: &weft_ir::Program,
    table: &nodes::NodeTable,
    at: &[crate::analysis::clause::ClauseRun],
) -> std::collections::BTreeMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> {
    let mut out = std::collections::BTreeMap::new();
    if at.is_empty() {
        return out;
    }
    let mut known: std::collections::BTreeMap<weft_ir::BodyId, Vec<weft_facts::NodeId>> =
        std::collections::BTreeMap::new();
    for (k, &n) in table.iter() {
        let nodes = known
            .entry(k.body)
            .or_insert_with(|| clause_runs(p, at, k.body).iter().map(|r| r.node).collect());
        if !nodes.is_empty() {
            out.insert(n, nodes.clone());
        }
    }
    out
}

/// The pairs of `Summary::self_kept` (stage ALIASRUN): each place that a
/// node changes (`mutates_at`, `lends_mut`) with each place that a variable
/// that is live after the node points into.
///
/// The rows `run_lends` ([`only_run_lends`]) give no pair: the run has the
/// places (part `kept`, [`kept_runs`]), and the caller knows what its value
/// changes.
fn self_kept(
    facts: &FnFacts,
    run_lends: &std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>,
) -> Vec<crate::analysis::apply::Pair> {
    use std::collections::BTreeSet;
    let mut writes: Vec<(weft_facts::NodeId, PlaceId)> = facts.mutates_at.clone();
    writes.extend(facts.lends_mut.iter().filter(|r| !run_lends.contains(r)));
    let at: BTreeSet<weft_facts::NodeId> = writes.iter().map(|&(n, _)| n).collect();
    let live = live_points(facts, &at);
    let mut out = Vec::new();
    for (n, m) in writes {
        for &k in live.get(&n).into_iter().flatten() {
            out.push((m, k, Clash::Ref));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The nodes that change a place through the result of an operation of a
/// caller (`|| g().clear()`). An operation itself only lends the places of a
/// caller (`lends_mut`): the caller knows what its clause changes.
fn caller_changes(facts: &FnFacts, roots: &alpha::Roots) -> Vec<weft_facts::NodeId> {
    let of_caller = |m: PlaceId| {
        let info = facts.places.get(facts.wild_base(m).unwrap_or(m).index());
        info.is_some_and(|i| matches!(roots.role(i.root), Some(alpha::Role::Caller)))
    };
    let rows = facts.mutates_at.iter().filter(|r| of_caller(r.1));
    rows.map(|r| r.0).collect()
}

/// The nodes that read a place through the result of an operation of a caller
/// (`print(g().len())`), and the nodes `inner` of callees that do so. An
/// operation itself also lends the place (`lends_mut`).
fn reads_caller(
    facts: &FnFacts,
    roots: &alpha::Roots,
    inner: &std::collections::BTreeSet<weft_facts::NodeId>,
) -> std::collections::BTreeSet<weft_facts::NodeId> {
    let of_caller = |q: PlaceId| {
        let base = facts.wild_base(q).unwrap_or(q);
        let info = facts.places.get(base.index());
        info.is_some_and(|i| matches!(roots.role(i.root), Some(alpha::Role::Caller)))
    };
    let mut reads: std::collections::BTreeSet<weft_facts::NodeId> = facts
        .reads_at
        .iter()
        .filter(|r| of_caller(r.1))
        .map(|r| r.0)
        .collect();
    for (n, _) in facts.lends_mut.iter().filter(|r| of_caller(r.1)) {
        reads.remove(n);
    }
    reads.extend(inner);
    reads
}

/// The pairs of `Summary::self_kept` with a place of a caller (hole hunt round
/// 82): code of the body uses a place through the result of an operation of a
/// caller, and a clause of the caller can give a place of the interface.
///
/// - A change, while a reference is live across the node or a task has the
///   place.
/// - A read, while a task changes the place.
///
/// The code of a clause runs where the operation runs: the nodes that run the
/// clause count too. The pairs of the callees are in `hx`.
fn caller_pairs(
    facts: &mut FnFacts,
    (p, table): (&weft_ir::Program, &nodes::NodeTable),
    roots: &mut alpha::Roots,
    hx: &crate::analysis::clause::Handlers,
) -> Vec<crate::analysis::apply::Pair> {
    use std::collections::BTreeSet;
    let mut out: Vec<_> = hx.inner_caller.iter().copied().collect();
    let mut reads = reads_caller(facts, roots, &hx.caller_reads_at);
    let mut changes = hx.caller_muts_at.clone();
    changes.extend(caller_changes(facts, roots));
    if reads.is_empty() && changes.is_empty() {
        return out;
    }
    let sites = clause_sites(p, table, &hx.runs);
    for set in [&mut reads, &mut changes] {
        let mut work: Vec<_> = set.iter().copied().collect();
        while let Some(n) = work.pop() {
            let more = sites.get(&n).into_iter().flatten();
            work.extend(more.copied().filter(|&m| set.insert(m)));
        }
    }
    let held = live_points(facts, &changes).into_values().flatten();
    let held: BTreeSet<PlaceId> = held.collect();
    let (mut with_change, mut with_read) = (BTreeSet::new(), BTreeSet::new());
    let tasks: BTreeSet<weft_facts::TaskId> = facts.spawned_at.iter().map(|r| r.0).collect();
    if !tasks.is_empty() {
        let succ = gret::successors(facts);
        for t in tasks {
            let on = gret::active(facts, &succ, t);
            let of = |rows: &[(weft_facts::TaskId, PlaceId)]| -> Vec<PlaceId> {
                rows.iter().filter(|r| r.0 == t).map(|r| r.1).collect()
            };
            if changes.iter().any(|n| on.contains(&n.index())) {
                with_change.extend(of(&facts.task_reads));
                with_change.extend(of(&facts.task_writes));
            }
            if reads.iter().any(|n| on.contains(&n.index())) {
                with_read.extend(of(&facts.task_writes));
            }
        }
    }
    if held.is_empty() && with_change.is_empty() && with_read.is_empty() {
        return out;
    }
    let caller = roots.caller(facts);
    out.extend(held.into_iter().map(|k| (caller, k, Clash::Ref)));
    out.extend(with_change.into_iter().map(|k| (caller, k, Clash::Task)));
    out.extend(with_read.into_iter().map(|k| (k, caller, Clash::Task)));
    out
}

/// The pairs `kept` of a task ([`caller_pairs`]) with a result of a value of
/// the interface (`Run::over`): `let r = f(); scope { s => s.spawn(|| print(r));
/// g().clear() }`. The caller that gives the value knows where the result
/// points.
fn caller_over(
    facts: &FnFacts,
    roots: &alpha::Roots,
    kept: &[crate::analysis::apply::Pair],
) -> Vec<(u32, bool, PlaceId)> {
    let role = |q: PlaceId| {
        let info = facts.places.get(facts.wild_base(q).unwrap_or(q).index());
        info.and_then(|i| roots.role(i.root))
    };
    let mut out = Vec::new();
    for &(m, k, how) in kept {
        for (a, b) in [(m, k), (k, m)] {
            if let (Clash::Task, Some(alpha::Role::Caller), Some(alpha::Role::Gret(i, c))) =
                (how, role(a), role(b))
            {
                out.push((i, c, a));
            }
        }
    }
    out
}

/// The pairs of `Summary::self_kept` for the tasks of a body: a place that a
/// task has and a place that a node has while the task can run, if one of
/// the two is a change (the premises of `task_conflict` of the spec with no
/// `overlaps`).
///
/// The first place of a pair is the change.
fn task_pairs(facts: &FnFacts) -> Vec<crate::analysis::apply::Pair> {
    use std::collections::{BTreeMap, BTreeSet};
    type Sets = (BTreeSet<PlaceId>, BTreeSet<PlaceId>);
    let tasks: BTreeSet<weft_facts::TaskId> = facts.spawned_at.iter().map(|r| r.0).collect();
    if tasks.is_empty() {
        return Vec::new();
    }
    let mut out = BTreeSet::new();
    let succ = gret::successors(facts);
    // The changes and the reads of each node.
    let mut at: BTreeMap<usize, Sets> = BTreeMap::new();
    for rows in [&facts.mutates_at, &facts.releases_at, &facts.lends_mut] {
        for &(n, q) in rows {
            at.entry(n.index()).or_default().0.insert(q);
        }
    }
    for &(q, n) in &facts.moved_part {
        at.entry(n.index()).or_default().0.insert(q);
    }
    for &(n, q) in &facts.reads_at {
        at.entry(n.index()).or_default().1.insert(q);
    }
    let of = |rows: &[(weft_facts::TaskId, PlaceId)], t| -> BTreeSet<PlaceId> {
        rows.iter().filter(|r| r.0 == t).map(|r| r.1).collect()
    };
    for t in tasks {
        let (writes, reads) = (of(&facts.task_writes, t), of(&facts.task_reads, t));
        let (mut w, mut r): Sets = Default::default();
        for n in gret::active(facts, &succ, t) {
            if let Some((nw, nr)) = at.get(&n) {
                w.extend(nw);
                r.extend(nr);
            }
        }
        let pairs = |ms: &BTreeSet<PlaceId>, xs: &BTreeSet<PlaceId>| -> Vec<_> {
            ms.iter()
                .flat_map(|&m| xs.iter().map(move |&x| (m, x, Clash::Task)))
                .collect()
        };
        out.extend(pairs(&writes, &w));
        out.extend(pairs(&writes, &r));
        out.extend(pairs(&w, &reads));
    }
    out.into_iter().collect()
}

/// The pairs of `Summary::self_kept` for the calls of a body: a place that a
/// call changes and a place of another argument (the premises of
/// `alias_conflict` of the spec with no `overlaps`).
fn call_pairs(facts: &FnFacts) -> Vec<crate::analysis::apply::Pair> {
    let mut args: std::collections::BTreeMap<weft_facts::NodeId, Vec<(PlaceId, u32)>> =
        std::collections::BTreeMap::new();
    for &(n, q, i) in &facts.call_arg {
        args.entry(n).or_default().push((q, i));
    }
    let mut out = std::collections::BTreeSet::new();
    for &(n, m, i) in &facts.call_mut {
        let others = args.get(&n).into_iter().flatten();
        out.extend(
            others
                .filter(|(q, j)| i != *j && *q != m)
                .map(|&(q, _)| (m, q, Clash::Call)),
        );
    }
    out.into_iter().collect()
}

/// Drops each pair of `pairs` (`Summary::self_kept`) of two places that one
/// parameter or one capture gives, if its type cannot hold two references
/// (`apply::many_refs`): then the two places are one reference.
fn one_value_pairs(
    p: &weft_ir::Program,
    tys: &mut weft_ir::TyTable,
    (facts, roots): (&FnFacts, &alpha::Roots),
    pairs: &mut Vec<crate::analysis::apply::Pair>,
) {
    use crate::analysis::apply::many_refs;
    use alpha::Role;
    let role = |q: PlaceId| roots.role(facts.places.get(q.index())?.root);
    // The parameter or the capture (`true`).
    let of = |q: PlaceId| match role(q)? {
        Role::Param(b, i) | Role::Held(b, i) => Some((b, i, false)),
        Role::Capture(b, k) | Role::CaptureHeld(b, k) | Role::CaptureDeep(b, k) => {
            Some((b, k, true))
        }
        _ => None,
    };
    let behind = |q: PlaceId| !matches!(role(q), Some(Role::Param(..) | Role::Capture(..)));
    let mut known = std::collections::BTreeMap::new();
    pairs.retain(|&(m, k, _)| {
        let Some(key) = of(m).filter(|x| of(k) == Some(*x)) else {
            return true;
        };
        // The type of the value, and if it is a reference or the variable of
        // a capture: then only the places behind it are of two references.
        let (many, one) = *known.entry(key).or_insert_with(|| {
            let (b, i, capture) = key;
            let ty = if capture {
                p.closure_of(b)
                    .and_then(|(c, _)| alpha::capture_ty(p, tys, c, i))
            } else {
                p.body(b).and_then(|x| {
                    let l = x.params.get(i as usize)?;
                    Some(x.locals.get(l.index())?.ty)
                })
            };
            let inner = ty.and_then(|t| match tys.try_get(t) {
                Some(weft_ir::Ty::Ref(x)) => Some(*x),
                _ => None,
            });
            let many = inner.or(ty).is_some_and(|t| many_refs(tys, t, false));
            (many, capture || inner.is_some())
        });
        many && (!one || (behind(m) && behind(k)))
    });
}

/// The `CaptureHeld` root of each capture of closure body `cb` that has one:
/// what the references in the value of the capture point into.
fn capture_roots(
    p: &weft_ir::Program,
    roots: &alpha::Roots,
    cb: weft_ir::BodyId,
) -> Vec<(u32, PlaceId)> {
    let n = p.closure_of(cb).map_or(0, |(_, d)| d.captures.len());
    (0..u32::try_from(n).unwrap_or(0))
        .filter_map(|k| Some((k, roots.capture_held_at(cb, k)?)))
        .collect()
}

/// The rows of `lends_mut` that only runs of values of the interface make,
/// with the copies at the task nodes of the calls (`Em::copy_lends`).
fn hows_lends(em: &templates::Em<'_>) -> std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)> {
    let runs: Vec<_> = em.run_lends.iter().chain(&em.copy_lends).copied().collect();
    only_run_lends(em.facts, &runs)
}

/// The rows of `lends_mut` that only a run of a value of the interface makes:
/// `run_lends` has the rows of these runs (`templates::Em::run_lends`).
fn only_run_lends(
    facts: &FnFacts,
    run_lends: &[(weft_facts::NodeId, PlaceId)],
) -> std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)> {
    only_runs(&facts.lends_mut, run_lends)
}

/// The rows of `runs` whose copies in `all` are all of `runs`.
fn only_runs(
    all: &[(weft_facts::NodeId, PlaceId)],
    runs: &[(weft_facts::NodeId, PlaceId)],
) -> std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)> {
    let mut left: std::collections::BTreeMap<(weft_facts::NodeId, PlaceId), usize> =
        std::collections::BTreeMap::new();
    for r in runs {
        let e = left.entry(*r).or_default();
        *e = e.saturating_add(1);
    }
    let mut out: std::collections::BTreeSet<_> = left.keys().copied().collect();
    for r in all {
        if let Some(e) = left.get_mut(r) {
            if *e == 0 {
                out.remove(r);
            }
            *e = e.saturating_sub(1);
        }
    }
    out
}

/// The nodes that read references that no variable has ([`kept_by_reads`]).
struct LateReads {
    /// What the references point into.
    root: PlaceId,
    /// The nodes that read a place of the references.
    reads: std::collections::BTreeSet<weft_facts::NodeId>,
    /// The nodes that end them: a new value of the place that has them.
    ends: std::collections::BTreeSet<weft_facts::NodeId>,
}

/// The nodes that use a place of the root of `root`: a read, a change or a
/// move. A change through a reference uses the reference too.
fn uses_of(facts: &FnFacts, root: PlaceId) -> std::collections::BTreeSet<weft_facts::NodeId> {
    let at = |q: PlaceId| facts.places.get(q.index()).map(|x| x.root);
    [
        &facts.reads_at,
        &facts.mutates_at,
        &facts.lends_mut,
        &facts.releases_at,
    ]
    .into_iter()
    .flatten()
    .copied()
    .chain(facts.moved_part.iter().map(|&(q, n)| (n, q)))
    .filter(|&(_, q)| at(q) == at(root))
    .map(|(n, _)| n)
    .collect()
}

/// The nodes that read a reference out of the value at root `value`: the
/// body has a copy of the reference after the node, and gives it back or
/// stores it (hole hunt round 62). What the reference points into has a root
/// of its own ([`uses_of`]).
fn copies_from(
    (p, tys): (&weft_ir::Program, &mut weft_ir::TyTable),
    (facts, roots): (&FnFacts, &alpha::Roots),
    value: PlaceId,
) -> Vec<weft_facts::NodeId> {
    let of = |q: PlaceId| facts.places.get(q.index()).map(|x| x.root);
    let mut known = std::collections::BTreeMap::new();
    facts
        .reads_at
        .iter()
        .filter(|&&(_, q)| of(q) == of(value))
        .filter(|&&(_, q)| {
            *known
                .entry(q)
                .or_insert_with(|| roots.gives_refs(p, tys, facts, q))
        })
        .map(|&(n, _)| n)
        .collect()
}

/// The reads of the references in the captures of closure body `cb`. A new
/// value of the capture ends the reference that it had at the entry. The
/// references behind a captured reference have a root of their own.
fn capture_reads(
    p: &weft_ir::Program,
    tys: &mut weft_ir::TyTable,
    (facts, roots, cb): (&FnFacts, &alpha::Roots, weft_ir::BodyId),
) -> Vec<LateReads> {
    let part = |q: PlaceId| roots.env_part(facts, cb, q);
    let held = capture_roots(p, roots, cb);
    let mut deep = Vec::new();
    for &(k, value) in &held {
        let Some(root) = roots.capture_deep_at(cb, k) else {
            continue;
        };
        let mut reads = uses_of(facts, root);
        reads.extend(copies_from((p, tys), (facts, roots), value));
        deep.push(LateReads {
            root,
            reads,
            ends: std::collections::BTreeSet::new(),
        });
    }
    held.iter()
        .map(|&(k, root)| LateReads {
            root,
            reads: facts
                .reads_at
                .iter()
                .filter(|(_, q)| part(*q).is_some_and(|(j, _)| j == k))
                .map(|&(n, _)| n)
                .collect(),
            ends: facts
                .mutates_at
                .iter()
                .filter(|(_, q)| part(*q) == Some((k, true)))
                .map(|&(n, _)| n)
                .collect(),
        })
        .chain(deep)
        .collect()
}

/// The reads through the references behind each parameter of body `b`, if it
/// can have two of them (`fn f(a: &(&T, &U)) { change(a.0); read(a.1) }`):
/// the value behind the parameter has them, not a variable.
fn param_reads(
    p: &weft_ir::Program,
    tys: &mut weft_ir::TyTable,
    (facts, roots, b): (&FnFacts, &alpha::Roots, weft_ir::BodyId),
) -> Vec<LateReads> {
    let Some(body) = p.body(b) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (i, l) in (0_u32..).zip(&body.params) {
        let Some(root) = roots.held_of(b, i) else {
            continue;
        };
        let ty = body.locals.get(l.index()).map(|x| x.ty);
        let Some(ty) = ty else {
            continue;
        };
        let inner = match tys.try_get(ty) {
            Some(&weft_ir::Ty::Ref(inner)) => inner,
            _ => ty,
        };
        if !crate::analysis::apply::many_refs(tys, inner, false) {
            continue;
        }
        let mut reads = uses_of(facts, root);
        if let Some(value) = roots.param_of(b, i) {
            reads.extend(copies_from((p, tys), (facts, roots), value));
        }
        out.push(LateReads {
            root,
            reads,
            ends: std::collections::BTreeSet::new(),
        });
    }
    out
}

/// The pairs of [`self_kept`] for the references `held` ([`capture_reads`],
/// [`param_reads`]): each place that a node changes, with the places that the
/// references point into which a later node reads.
///
/// The references are in a part of the environment or in a value behind a
/// parameter, not in a variable, so they have no `uses` rows. A read of
/// their place (`reads_at`) is the use.
///
/// A run of a value of the interface keeps the same references (part `kept`
/// of `runs`, [`kept_runs`]), and so does an operation of `ops` (they go to
/// `kept_ops`). The rows `run_lends` of these runs give no
/// pair: the caller knows what its value changes.
fn kept_by_reads(
    facts: &FnFacts,
    held: &[LateReads],
    run_lends: &std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>,
    waiting: &Waiting<'_>,
    (ops, kept_ops): (
        &[Op<'_, '_>],
        &mut Vec<(weft_facts::NodeId, String, PlaceId)>,
    ),
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
) -> Vec<crate::analysis::apply::Pair> {
    use std::collections::{BTreeMap, BTreeSet};
    if held.is_empty() {
        return Vec::new();
    }
    let mut writes: BTreeMap<weft_facts::NodeId, Vec<PlaceId>> = BTreeMap::new();
    let lends = facts.lends_mut.iter().filter(|r| !run_lends.contains(r));
    for &(n, m) in facts.mutates_at.iter().chain(lends) {
        writes.entry(n).or_default().push(m);
    }
    let run_nodes: Vec<BTreeSet<weft_facts::NodeId>> = runs
        .iter()
        .map(|(r, _)| {
            let mut ns: BTreeSet<weft_facts::NodeId> =
                waiting.nodes(r.body).into_iter().map(|x| x.0).collect();
            ns.extend(r.nodes.iter().copied());
            ns
        })
        .collect();
    if writes.is_empty() && run_nodes.is_empty() {
        return Vec::new();
    }
    let mut preds: BTreeMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(a, b) in &facts.cfg_edge {
        preds.entry(b).or_default().push(a);
    }
    let mut out = Vec::new();
    for LateReads { root, reads, ends } in held {
        let root = *root;
        // The nodes with a read on a path after them.
        let mut before: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
        let mut work: Vec<weft_facts::NodeId> = reads.iter().copied().collect();
        while let Some(q) = work.pop() {
            for &x in preds.get(&q).into_iter().flatten() {
                if !ends.contains(&x) && before.insert(x) {
                    work.push(x);
                }
            }
        }
        for n in &before {
            out.extend(
                writes
                    .get(n)
                    .into_iter()
                    .flatten()
                    .map(|&m| (m, root, Clash::Ref)),
            );
        }
        for ((r, _), ns) in runs.iter_mut().zip(&run_nodes) {
            if ns.iter().any(|n| before.contains(n)) && !r.kept.contains(&root) {
                r.kept.push(root);
            }
        }
        for (n, e, around) in ops {
            if before.contains(n) || around.iter().any(|x| before.contains(&x.0)) {
                kept_ops.push((*n, (*e).to_owned(), root));
            }
        }
    }
    for (r, _) in runs {
        r.kept.sort();
    }
    out.sort();
    out.dedup();
    out
}

/// The part `after` of each run of `runs` (`Run::after`, hole C1-H1 of
/// stage C1.1): the values of the interface whose run node is a run node
/// of code of a caller whose re-entry edges reach the run
/// (`Cycles::code_from`). The key of a run is `(param, capture, result)`:
/// a run of a result of a parameter comes after the run of the parameter
/// that gives it (gap G3 of stage C1.5). The run itself does not count: a
/// second run node of its key, or a loop, makes it `many` already.
fn runs_after(
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
    cycles: &crate::analysis::widen::Cycles,
) {
    let at: Vec<(
        (weft_ir::BodyId, weft_ir::BlockId),
        crate::analysis::summary::RunKey,
    )> = runs
        .iter()
        .map(|(r, _)| ((r.body, r.block), (r.param, r.capture, r.result)))
        .collect();
    for (r, _) in runs.iter_mut() {
        let from = cycles.code_from(r.body, r.block);
        if from.is_empty() {
            continue;
        }
        let own = (r.param, r.capture, r.result);
        r.after.extend(
            at.iter()
                .filter(|(k, key)| *key != own && from.contains(k))
                .map(|(_, key)| *key),
        );
    }
}

/// Adds the cycles of the re-entry edges after the new run nodes `new` of
/// `dyn_rows` to `cycles`. A node where only code of a caller for a value
/// of the interface can resume more than once goes in with
/// `Cycles::add_code_rows_at` (issue #56).
fn row_cycles(
    cycles: &mut crate::analysis::widen::Cycles,
    p: &weft_ir::Program,
    comp: &[weft_ir::BodyId],
    hx: &crate::analysis::clause::Handlers,
    new: &[(weft_ir::BodyId, weft_ir::BlockId)],
) {
    let (strict, code): (Vec<_>, Vec<_>) = new.iter().partition(|k| hx.real_rows.contains(k));
    cycles.add_rows_at(p, comp, &strict);
    cycles.add_code_rows_at(p, comp, &code);
}

/// Counts the run nodes of `real_rows` that an earlier run of the analysis
/// found as nodes of code of a caller only (`row_cycles`) as cycles of
/// their own.
fn real_row_cycles(
    cycles: &mut crate::analysis::widen::Cycles,
    p: &weft_ir::Program,
    comp: &[weft_ir::BodyId],
    hx: &crate::analysis::clause::Handlers,
) {
    let real: Vec<_> = hx.real_rows.iter().copied().collect();
    cycles.add_rows_at(p, comp, &real);
}

/// New tables of the handlers for a new run of the analysis: they keep the
/// run nodes that a run found ([`new_rows`]).
fn fresh_handlers(hx: &mut crate::analysis::clause::Handlers) -> crate::analysis::clause::Handlers {
    let mut out = crate::analysis::clause::Handlers::default();
    out.dyn_rows = std::mem::take(&mut hx.dyn_rows);
    out.real_rows = std::mem::take(&mut hx.real_rows);
    out.escapes = std::mem::take(&mut hx.escapes);
    out.seed_ok = std::mem::take(&mut hx.seed_ok);
    out.seed_given = std::mem::take(&mut hx.seed_given);
    out.waiting = hx.waiting.carry_over();
    out
}

/// Why the program with a dispatch keeps its fallback (plan stage R0z Z6).
///
/// The analysis finds a value at the test that is not a closure of the static
/// set, or an arm that it finds dead and that the static check cannot make
/// dead.
pub const DISPATCH_MISS: &str =
    "a dispatch whose value can be a value that its tests do not know (plan stage R0z Z6)";

/// Why the program with a dispatch keeps its fallback (plan stage R0z Z6): a
/// block of a dispatch is a node of a row (a re-entry of stage R0k-c2 or Z7).
pub const DISPATCH_ROW: &str =
    "a dispatch at a node that can wait at a `multi` operation (plan stage R0z Z6)";

/// The checks of the dispatches of the bodies `bodies` of a component after the
/// last run of the analysis (plan stage R0z Z6, `weft_ir::Dispatch`).
///
/// - A block of a dispatch (a test, an arm entry, a block of the region of an
///   arm) that is a node of a row (`rows`, the rows that the analysis found,
///   [`frames::clause_dyn_row`]) notes [`DISPATCH_ROW`].
/// - A dispatch whose first test the analysis reached, where the value can be
///   a value that is not a closure of the dispatch, notes [`DISPATCH_MISS`].
/// - An arm of a reached dispatch that got no state is dead
///   (`analysis::transfer::dispatch_cut`): its blocks get no templates
///   (`emit_blocks` skips a block with no state). If the static check of the
///   arm allows it (`weft_ir::DispatchArm::killable`), the `cfg_edge` into
///   its entry goes, so the fact oracle (which reads these facts) fails if a
///   run takes the arm. Else the static set and the analysis do not agree:
///   [`DISPATCH_MISS`].
fn dispatch_checks(
    p: &weft_ir::Program,
    bodies: &[weft_ir::BodyId],
    hx: &crate::analysis::clause::Handlers,
    rows: &std::collections::BTreeSet<(weft_ir::BodyId, weft_ir::BlockId)>,
    table: &nodes::NodeTable,
    facts: &mut FnFacts,
) {
    let note = |reason: &str| {
        crate::analysis::clause::note_pending(Unsupported {
            group: Group::C,
            reason: reason.to_string(),
        });
    };
    for d in &p.dispatches {
        if !bodies.contains(&d.body) {
            continue;
        }
        let mut blocks: Vec<weft_ir::BlockId> = d.blocks().collect();
        for a in &d.arms {
            if let Some(r) = a.region.and_then(|i| p.regions.get(i)) {
                blocks.extend(r.blocks.iter().copied());
            }
        }
        let row = blocks.iter().any(|&k| {
            rows.contains(&(d.body, k))
                || hx.dyn_rows.contains(&(d.body, k))
                || frames::clause_dyn_row(d.body, k)
        });
        if row {
            note(DISPATCH_ROW);
        }
        let Some(first) = d.arms.first().map(|a| a.test) else {
            continue;
        };
        if !hx.dispatch_reached.contains(&(d.body, first)) {
            continue;
        }
        if hx.dispatch_miss.contains(&(d.body, first)) {
            note(DISPATCH_MISS);
        }
        for a in &d.arms {
            if hx.dispatch_live.contains(&(d.body, a.entry)) {
                continue;
            }
            if !a.killable {
                note(DISPATCH_MISS);
                continue;
            }
            if let Some(n) = table.first(d.body, a.entry, nodes::NORMAL) {
                facts.cfg_edge.retain(|&(_, to)| to != n);
            }
        }
    }
}

/// The `Main` node of the `handle` of each handled body of the component
/// `comp` in the node table `table`.
fn handled_entries(
    p: &weft_ir::Program,
    comp: &[weft_ir::BodyId],
    table: &nodes::NodeTable,
) -> Vec<(weft_ir::BodyId, weft_facts::NodeId)> {
    let mut out = Vec::new();
    for &b in comp {
        let Some(x) = p.body(b) else {
            continue;
        };
        let (weft_ir::BodyKind::Handled(h), Some(site)) = (x.kind, x.parent) else {
            continue;
        };
        let Some(s) = p.body(site) else {
            continue;
        };
        let block = s.blocks.iter().position(|blk| {
            !blk.cleanup
                && matches!(blk.term.kind, weft_ir::TermKind::Handle { handler, .. } if handler == h)
        });
        let Some(block) = block.and_then(|i| u32::try_from(i).ok()) else {
            continue;
        };
        let key = nodes::NodeKey {
            body: site,
            block: weft_ir::BlockId(block),
            at: nodes::TERM,
            phase: nodes::Phase::Main,
            dest: nodes::NORMAL,
        };
        if let Some(n) = table.get(key) {
            out.push((b, n));
        }
    }
    out
}

/// Why a program keeps its fallback (stage RCODE-P1, R-SEED-ORDER).
///
/// A closure body runs a closure whose facts come before it in the component, and
/// gives a parameter of that closure a new function value. The facts of the
/// first closure have no run of that value at the run node of its parameter.
pub const SEED_ORDER: &str = "a closure body gives a function value to a parameter of a closure whose facts come before it (stage RCODE-P1, R-SEED-ORDER)";

/// The state where S-direct closure body `cb` runs (stage RCODE-P1): the
/// state before its one call, if the closure has a parameter seed and the
/// facts of the maker reached the call. Else `None`, and the closure starts
/// from the join of the states of its maker, as on main.
fn site_seed(
    p: &weft_ir::Program,
    cb: weft_ir::BodyId,
    sites: &seeds::Sites,
    states: &std::collections::BTreeMap<
        (weft_ir::BodyId, weft_ir::BlockId),
        Option<crate::analysis::State>,
    >,
    hx: &crate::analysis::clause::Handlers,
) -> Option<crate::analysis::State> {
    let (c, _) = p.closure_of(cb)?;
    let at = sites.direct.get(&c)?;
    if !hx.param_seeds.keys().any(|(x, _)| *x == c) {
        return None;
    }
    states.get(at)?.clone()
}

/// The parameters of function body `b` that can hold a function value.
fn fn_params(tys: &weft_ir::TyTable, b: &weft_ir::Body) -> Vec<u32> {
    b.params
        .iter()
        .zip(0u32..)
        .filter(|(l, _)| {
            b.locals
                .get(l.index())
                .is_some_and(|d| crate::props::ir_has_fns(tys, d.ty) || tys.mentions_param(d.ty))
        })
        .map(|(_, i)| i)
        .collect()
}

/// The parameter seeds of one closure (`Handlers::param_seeds`).
type SeedSnap = Vec<(u32, crate::analysis::Tree)>;

/// The parameter seeds of closure `c` in `hx` (R-SEED-ORDER).
fn seed_snap(hx: &crate::analysis::clause::Handlers, c: weft_ir::ClosureId) -> SeedSnap {
    hx.param_seeds
        .iter()
        .filter(|((x, _), _)| *x == c)
        .map(|((_, k), v)| (*k, v.clone()))
        .collect()
}

/// What the facts of a closure body read ([`emit_closure`]).
struct ClosureCx<'a> {
    /// The analysis.
    a: &'a Analysis,
    /// The program.
    p: &'a weft_ir::Program,
    /// The summaries, with those of the closures of the component.
    sums: &'a crate::analysis::Summaries,
    /// The blocks of the component that are in a cycle of the CFG.
    cycles: &'a crate::analysis::widen::Cycles,
    /// The values of the maker where the closure can run: the join of its
    /// states before each terminator and before each closure literal.
    seed: crate::analysis::State,
    /// The handlers whose capability a closure of the component took out of
    /// the `handle` (W0313 at the `handle`, plan stage F17): a run of such
    /// a closure is not checked.
    escapes: &'a [(weft_ir::HandlerId, crate::analysis::clause::Escape)],
    /// The task of each spawn site of the component (plan stage F19): a
    /// spawn in a closure body on a scope of its maker.
    task_ids: &'a std::collections::BTreeMap<weft_ir::SpawnId, weft_facts::TaskId>,
}

/// What the facts of a closure body write into ([`emit_closure`]): the
/// tables of the component.
struct ClosureOut<'a, 'b> {
    /// The types.
    tys: &'b mut weft_ir::TyTable,
    /// The capabilities that leave their handler that a closure body found
    /// (W0313, plan stage F17).
    escapes: &'b mut Vec<(weft_ir::HandlerId, crate::analysis::clause::Escape)>,
    /// The W0204 errors of the closures that leave a closure body
    /// ([`kept_escapes`]).
    late: &'b mut Vec<Diagnostic>,
    /// W0314 of the bodies (plan stage F19).
    w0314: &'b mut Vec<(weft_ir::Span, String)>,
    /// The ends of the tasks of the bodies (`templates::task_end_lends`).
    task_ends: &'b mut Vec<(weft_facts::TaskId, weft_facts::NodeId)>,
    /// The frame variables of the tasks of the bodies.
    task_frames: &'b mut Vec<(weft_facts::TaskId, weft_facts::VarId)>,
    /// The facts of the component.
    facts: &'b mut FnFacts,
    /// The roots of the component.
    roots: &'b mut alpha::Roots,
    /// The variables of the component.
    vars: &'a vars::Vars,
    /// The versions of the parts.
    holders: &'b mut holders::Holders,
    /// The `@ uniq` mode of each variable.
    uniq: &'b mut std::collections::BTreeMap<weft_facts::VarId, bool>,
    /// The nodes of the component.
    table: &'b mut nodes::NodeTable,
    /// The references that the bodies put behind a reference parameter.
    stored: &'b mut Vec<templates::Stored>,
    /// The runs of clauses at the performs of closure bodies through a
    /// captured capability (plan stage F16).
    runs: &'b mut Vec<crate::analysis::clause::ClauseRun>,
    /// The facts of the part `waits` of the clauses: a clause can call a
    /// function that starts a task and waits at an operation (hole hunt
    /// round 23).
    waits: &'b mut crate::analysis::tasks::WaitRaw,
    /// The effects that a task of a clause performs through a handler of a
    /// caller (part `task_effects`, hole hunt round 23).
    task_effects: &'b mut std::collections::BTreeSet<String>,
    /// The runs of the values of the interface in a clause
    /// ([`templates::Em::turn_at`]).
    turns: &'b mut Vec<(weft_ir::BodyId, crate::analysis::tasks::TurnAt)>,
}

/// The `CaptureHeld` root of capture `k` of closure body `cb`, if its type
/// `ty` can hold a reference, also through a type parameter.
fn capture_held(
    cx: &mut crate::analysis::Cx<'_>,
    cb: weft_ir::BodyId,
    k: u32,
    ty: Option<weft_ir::TyId>,
) -> Option<weft_facts::PlaceId> {
    let t = ty?;
    let props = crate::props::ir_props(cx.tys, t);
    if !props.holds_refs {
        if !props.generic {
            return None;
        }
        if !crate::props::ir_has_fns(cx.tys, t) {
            cx.roots.note_generic_held(cb, k);
        }
    }
    Some(cx.roots.capture_held_of(cx.p, cx.facts, cb, k))
}

/// The value of the environment local of closure body `cb` at its entry
/// (`docs/ir.md` 6.5).
///
/// With no `seed` (the summary of the closure, in the terms of its
/// interface): a `ByRef` capture points into its `Capture` root, and a
/// `ByMove` capture holds what its `CaptureHeld` root stands for. With the
/// state `seed` of the maker (the instantiated facts): a `ByRef` capture
/// points into the places of its source in the maker, and a `ByMove`
/// capture holds the value of its source.
///
/// # Errors
///
/// The errors of α.
fn env_value(
    cx: &mut crate::analysis::Cx<'_>,
    cb: weft_ir::BodyId,
    seed: Option<&crate::analysis::State>,
) -> Result<crate::analysis::Tree, alpha::AlphaError> {
    use crate::analysis::{AbsVal, PathStep, Tree};
    use weft_ir::CaptureMode;
    let p = cx.p;
    let Some((c, decl)) = p.closure_of(cb) else {
        return Ok(Tree::none());
    };
    let mut t = Tree::leaf(AbsVal::plain());
    for (k, cap) in decl.captures.iter().enumerate() {
        let k32 = u32::try_from(k).unwrap_or(u32::MAX);
        let v = match (cap.mode, seed) {
            (CaptureMode::ByRef, None) => {
                let name = alpha::capture_name(p, c, k32);
                Tree::leaf(AbsVal::refs([cx.roots.capture(cx.facts, cb, k32, &name)]))
            }
            (CaptureMode::ByRef, Some(st)) => {
                let of = cx.hx.waiting.of_maker(cx.p, decl.maker, st);
                let a = crate::analysis::transfer::alpha(cx, decl.maker, &of, &cap.source)?;
                Tree::leaf(AbsVal::refs(a.places))
            }
            // A value of a type parameter can be or hold a reference: the
            // caller knows the type (`fn konst<B>(b: B) -> fn() -> B { || b }`).
            (CaptureMode::ByMove, None) => {
                let ty = alpha::capture_ty(p, cx.tys, c, k32);
                let linear = ty.is_some_and(|t| crate::props::ir_props(cx.tys, t).linear);
                let mut v = AbsVal::of_type(linear);
                v.refs.extend(capture_held(cx, cb, k32, ty));
                Tree::leaf(v)
            }
            (CaptureMode::ByMove, Some(st)) => {
                let of = cx.hx.waiting.of_maker(cx.p, decl.maker, st);
                crate::analysis::transfer::place_value(cx, decl.maker, &of, &cap.source)?
            }
            // A `Kept` reference points into the `CaptureHeld` root, as a
            // reference through the capture does (stage F12).
            (CaptureMode::Kept, None) => {
                let ty = alpha::capture_ty(p, cx.tys, c, k32);
                let mut v = AbsVal::plain();
                v.refs.extend(capture_held(cx, cb, k32, ty));
                Tree::leaf(v)
            }
            // A captured capability (stage R0d): the field of the
            // environment stands for it, so a closure that the body makes
            // and that captures it again performs through this capture
            // (`clause::env_cap_of`).
            (CaptureMode::Cap, _) => {
                let Some(&env) = p.body(cb).and_then(|b| b.params.first()) else {
                    continue;
                };
                let q = weft_ir::Place {
                    local: env,
                    proj: vec![weft_ir::Proj::Field(weft_ir::FieldIdx(k32))],
                };
                let a = alpha::alpha(p, cx.tys, cx.facts, cx.roots, cb, &q)?;
                let mut v = AbsVal::plain();
                v.caps.extend(a.places);
                Tree::leaf(v)
            }
            _ => continue,
        };
        let mut v = v;
        // In the terms of the interface, a function value of a capture is
        // the value that the run node gives (stage F12, part `runs`). A
        // value of a type parameter can be one too: the closure can give it
        // to code of a caller (`|| g(t)`, hole hunt round 26).
        let fns = alpha::capture_ty(p, cx.tys, c, k32)
            .is_some_and(|t| crate::props::ir_has_fns(cx.tys, t) || cx.tys.mentions_param(t));
        if seed.is_none() && fns && cap.mode != CaptureMode::ByRef {
            v.top.fns.insert(crate::analysis::FnVal::Capture(k32));
        }
        t.kids.insert(PathStep::Field(k32), v);
    }
    Ok(t)
}

/// The summary of closure body `cb` in the terms of its interface
/// (`docs/ir.md` 6.7): the facts of the body alone, with `Arg` roots for its
/// captures and parameters, projected onto the interface
/// (`crate::analysis::summarize::closure`).
///
/// # Errors
///
/// Returns [`Unsupported`] for a construct that the fact generator does not
/// support yet in the body.
fn closure_summary(
    a: &Analysis,
    built: &Built,
    sums: &crate::analysis::Summaries,
    (cb, unit): (weft_ir::BodyId, &[weft_ir::BodyId]),
) -> Result<crate::analysis::Summary, Unsupported> {
    let p = &built.program;
    let mut tys = built.tys.clone();
    let mut facts = FnFacts::default();
    // A closure body with handlers inside (stage R0d): its handled bodies
    // splice into it, and its clauses are components of the facts of the
    // summary, as for a function body.
    let nested = unit.len() > 1;
    let comp: Vec<weft_ir::BodyId> = if nested { unit.to_vec() } else { vec![cb] };
    let vars = vars::Vars::build(p, &mut tys, &mut facts, &comp);
    let mut roots = alpha::Roots::default();
    roots.set_field_places(&a.program);
    let frames = if nested {
        frames::Frames::of_bodies(p, &tys, sums, &comp)
    } else {
        frames::Frames::of_body(p, &tys, sums, cb)
    };
    let body = p
        .bodies
        .get(cb.index())
        .ok_or_else(|| unsupported(&alpha::AlphaError::BadPlace("no body".to_string())))?;
    let sp = weft_facts::Span {
        lo: body.origin.span.lo,
        hi: body.origin.span.hi,
    };
    let en = facts.add_ir_node(sp, "closure entry", "closure entry", "");
    let mut table = nodes::NodeTable::default();
    let splices = handlers::Splices::new(p, &comp);
    let spliced = if nested { splices.of(cb) } else { vec![cb] };
    for &b in &spliced {
        table.add_body(p, &tys, b, &mut facts, &frames);
    }
    if nested {
        for &b in &spliced {
            table.splice(p, &mut facts, b, &frames);
        }
    }
    if let Some(first) = table.first(cb, body.entry, nodes::NORMAL) {
        facts.cfg_edge.push((en, first));
    }
    let params = decls::closure_params(p, &mut tys, &mut facts, &mut roots, cb)
        .map_err(|e| unsupported(&e))?;
    let mut cycles = crate::analysis::widen::Cycles::of(p, &comp);
    if nested {
        cycles.add_handlers(p, &comp, &frames);
    }
    cycles.add_rows(p, &tys, sums, &comp);
    cycles.add_captured(p, &tys, &comp);
    let mut known: std::collections::BTreeSet<(weft_ir::BodyId, weft_ir::BlockId)> = spliced
        .iter()
        .flat_map(|&b| {
            frames::row_multi_nodes(p, &tys, sums, b)
                .into_iter()
                .map(move |x| (b, x))
        })
        .collect();
    table.row_reentry_edges(
        p,
        &mut facts,
        cb,
        &known.iter().copied().collect::<Vec<_>>(),
    );
    clause_row_edges(&mut table, p, &tys, sums, &mut facts, &frames, cb, &spliced);
    let mut hx = crate::analysis::clause::Handlers::default();
    let (env, states) = loop {
        let r = {
            let mut cx = crate::analysis::Cx {
                p,
                tys: &mut tys,
                facts: &mut facts,
                roots: &mut roots,
                sums,
                cycles: &cycles,
                hx: &mut hx,
            };
            let env = env_value(&mut cx, cb, None).map_err(|e| unsupported(&e))?;
            let mut init = decls::entry_state(p, cb, &params.entry).map_err(|e| unsupported(&e))?;
            if let Some(&e) = body.params.first() {
                init.write((cb, e), &[], env.clone());
                // A task handle that the closure captures by move holds a
                // task of the maker (plan stage F18).
                for (k, cap) in p
                    .closure_of(cb)
                    .map(|(_, d)| d.captures.as_slice())
                    .unwrap_or_default()
                    .iter()
                    .enumerate()
                {
                    let maker = p.closure_of(cb).map(|(_, d)| d.maker);
                    let task = maker
                        .and_then(|m| alpha::place_ty(p, cx.tys, m, &cap.source))
                        .is_some_and(|t| crate::analysis::tasks::is_task(cx.tys, t));
                    if task && cap.mode == weft_ir::CaptureMode::ByMove {
                        let k = u32::try_from(k).unwrap_or(u32::MAX);
                        crate::analysis::tasks::add_iface(
                            &mut init,
                            (cb, e),
                            &[crate::analysis::PathStep::Field(k)],
                            k,
                        );
                    }
                }
            }
            let states = crate::analysis::run(&mut cx, cb, init).map_err(|e| unsupported(&e))?;
            (env, states)
        };
        let new = new_rows(&hx, &mut known);
        if new.is_empty() && !hx.waiting.stale {
            real_row_cycles(&mut cycles, p, &comp, &hx);
            break r;
        }
        row_cycles(&mut cycles, p, &comp, &hx, &new);
        table.row_reentry_edges(p, &mut facts, cb, &new);
        hx = fresh_handlers(&mut hx);
    };
    table.again_nodes(p, &mut facts, &hx.again_spawns);
    table.late_slot_nodes(p, &mut facts, &frames, &hx.late_slots);
    let mut uniq = std::collections::BTreeMap::new();
    let mut holders = holders::Holders::new(vars.holder_parts());
    holders.mark_lists(&vars.list_vars());
    // The tasks that start and end in a run of the closure (stage R0e): a
    // spawn on a scope inside the closure body and a branch of a `fork`
    // there. Their facts give the part `runs` (a value of the interface that
    // runs as a task) and the pins of the summary. A task of a scope of the
    // maker has no task here: a node that runs the closure starts it (part
    // `tasks`).
    let site_scopes = hx.site_scopes.clone();
    let owned = |s: weft_ir::SpawnId| {
        p.spawns.get(s.index()).is_some_and(|d| d.fork)
            || handlers::owned_site(p, cb, s)
            || handlers::owned_by_value(p, cb, &site_scopes, s)
    };
    // A closure that the body makes can start a task in a scope of the body
    // (`|| { scope { s => apply(|| { s.spawn(p); .. }) } }`): the task starts
    // and ends in the run of the body too.
    let made: Vec<weft_ir::SpawnId> = (0..p.spawns.len())
        .filter_map(|i| u32::try_from(i).ok().map(weft_ir::SpawnId))
        .filter(|&s| p.spawns.get(s.index()).is_some_and(|d| !d.fork) && owned(s))
        .collect();
    hx.task_ids = decls::tasks_where(p, &comp, &mut facts, owned, &made);
    // The code of a closure that the body makes is not in these facts: the
    // nodes that run it give the places of its tasks (hole hunt round 26).
    hx.made_sites = made
        .iter()
        .copied()
        .filter(|&s| !handlers::spawned_in(p, &comp, s))
        .collect();
    let has_tasks = !hx.task_ids.is_empty();
    let closure_then: Vec<(u32, bool)>;
    let mut closure_waits: crate::analysis::tasks::WaitRaw;
    let closure_before_at: Vec<(u32, bool, weft_facts::NodeId)>;
    let closure_before_in: Vec<(u32, bool)>;
    let run_multi: Vec<weft_facts::NodeId>;
    let mut closure_hows: Vec<crate::analysis::tasks::RawHow>;
    let closure_plain_at: Vec<(u32, bool, weft_facts::NodeId)>;
    let closure_inner_hows: Vec<crate::analysis::tasks::RawHow>;
    let closure_task_runs: Vec<(weft_facts::TaskId, u32, bool, bool)>;
    let closure_maker_runs: Vec<crate::analysis::tasks::MakerRun>;
    let closure_run_at: Vec<(u32, bool, weft_facts::NodeId)>;
    let closure_inherited: Vec<crate::analysis::tasks::Inherited>;
    let mut closure_aparts: crate::analysis::apart::Aparts;
    let closure_turn_at: Vec<crate::analysis::tasks::TurnAt>;
    let closure_opaque: Vec<weft_facts::TaskId>;
    let closure_made_kept: Vec<crate::analysis::apply::Pair>;
    let closure_run_lends: std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>;
    let closure_run_reads: std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>;
    let closure_unknown: bool;
    param_slots(p, &mut tys, &mut facts, &mut roots, &mut holders, cb);
    let (returns, aborts, runs, made, (run_nodes, own_lends, started, mut closure_task_effects)) = {
        let mut em = templates::Em {
            p,
            sema: &a.program,
            tys: &mut tys,
            facts: &mut facts,
            roots: &mut roots,
            vars: &vars,
            holders: &mut holders,
            body: cb,
            cleanup: false,
            ret_places: None,
            uniq: &mut uniq,
            skip_s: None,
            taken: Vec::new(),
            sums,
            cycles: &cycles,
            stored: Vec::new(),
            at: (weft_ir::BlockId(0), 0),
            returns: Vec::new(),
            runs: Vec::new(),
            kept: Vec::new(),
            code_multi: false,
            code_unknown: false,
            run_nodes: Vec::new(),
            run_multi: Vec::new(),
            own_lends: Vec::new(),
            run_lends: Vec::new(),
            run_reads: Vec::new(),
            value_lends: Vec::new(),
            copy_lends: Vec::new(),
            run_writes: std::collections::BTreeSet::new(),
            task_runs: Vec::new(),
            task_with: Vec::new(),
            second: std::collections::BTreeMap::new(),
            made_kept: Vec::new(),
            inner_hows: Vec::new(),
            ifaces: None,
            maker_site: None,
            maker_runs: Vec::new(),
            maker_at: std::collections::BTreeSet::new(),
            run_at: Vec::new(),
            then_runs: Vec::new(),
            before_runs: Vec::new(),
            before_at: Vec::new(),
            run_during: Vec::new(),
            turn_at: Vec::new(),
            in_task: None,
            in_task_self: false,
            unself: std::collections::BTreeSet::new(),
            code_opaque: Vec::new(),
            task_nodes: Vec::new(),
            late_nodes: Vec::new(),
            wait_nodes: Vec::new(),
            abort_starts: Vec::new(),
            waits: crate::analysis::tasks::WaitRaw::default(),
            started: Vec::new(),
            task_effects: std::collections::BTreeSet::new(),
            w0314: Vec::new(),
            task_end_list: Vec::new(),
            task_frames: Vec::new(),
            last: Some(crate::analysis::State::new()),
            runtime_starts: false,
            aborts: std::collections::BTreeSet::new(),
            union: Some(crate::analysis::State::new()),
            sites: None,
            temp_src: std::collections::HashMap::new(),
            hx: &mut hx,
        };
        templates::closure_entry(&mut em, en, &params.entry, &env).map_err(|e| unsupported(&e))?;
        emit_blocks(&mut em, &table, &frames, &states, body).map_err(|e| unsupported(&e))?;
        if has_tasks {
            templates::task_ends(&mut em);
        }
        closure_plain_at = plain_at(&em.run_at, &em.maker_at);
        closure_aparts = crate::analysis::apart::Aparts::new(
            (p, em.tys),
            em.facts,
            em.roots,
            &em.runs,
            &em.second,
        );
        closure_aparts.set_runs(hows_lends(&em), std::mem::take(&mut em.run_writes));
        closure_aparts.add_own(&em.hx.own_writes);
        closure_hows = crate::analysis::tasks::task_hows(
            em.facts,
            &em.task_runs,
            &closure_plain_at,
            &em.task_with,
            &closure_aparts,
        );
        closure_inner_hows = std::mem::take(&mut em.inner_hows);
        crate::analysis::tasks::mark_self(&mut closure_hows, &em.unself);
        closure_task_runs = std::mem::take(&mut em.task_runs);
        closure_maker_runs = std::mem::take(&mut em.maker_runs);
        closure_run_at = em.run_at.clone();
        closure_inherited = std::mem::take(&mut em.run_during);
        closure_turn_at = std::mem::take(&mut em.turn_at);
        closure_made_kept = std::mem::take(&mut em.made_kept);
        closure_run_lends = only_run_lends(em.facts, &std::mem::take(&mut em.run_lends));
        closure_run_reads = only_runs(&em.facts.reads_at, &std::mem::take(&mut em.run_reads));
        closure_opaque = std::mem::take(&mut em.code_opaque);
        closure_then = then_runs(em.facts, &em.run_at, &em.then_runs);
        closure_waits = waits_of_calls(std::mem::take(&mut em.waits), &table);
        closure_before_at = std::mem::take(&mut em.before_at);
        closure_before_in = std::mem::take(&mut em.before_runs);
        run_multi = std::mem::take(&mut em.run_multi);
        closure_unknown = em.code_unknown;
        (
            std::mem::take(&mut em.returns),
            std::mem::take(&mut em.aborts),
            std::mem::take(&mut em.runs),
            em.union.take().map(|mut u| {
                if let Some(l) = &em.last {
                    u.join(l);
                }
                u
            }),
            (
                std::mem::take(&mut em.run_nodes),
                std::mem::take(&mut em.own_lends),
                std::mem::take(&mut em.started),
                std::mem::take(&mut em.task_effects),
            ),
        )
    };
    let (mut runs, mut made) = (runs, made);
    let mut clause_started: Vec<u32> = Vec::new();
    let mut clause_hows: Vec<crate::analysis::tasks::RawHow> = Vec::new();
    let mut clause_turns = Vec::new();
    let mut clause_at: Vec<(weft_ir::BodyId, (u32, bool, weft_facts::NodeId))> = Vec::new();
    let mut rests = handlers::Rests::new();
    let mut clause_inherited: Vec<crate::analysis::tasks::Inherited> = Vec::new();
    // The clauses inside the closure body (stage R0d): their facts, then the
    // code of each clause at the nodes that run it, as in [`emit_parts`].
    if nested {
        let tasks = std::collections::BTreeMap::new();
        let mut clauses: Vec<weft_ir::BodyId> = comp
            .iter()
            .copied()
            .filter(|&b| {
                p.body(b)
                    .is_some_and(|x| matches!(x.kind, weft_ir::BodyKind::Clause(..)))
            })
            .collect();
        clauses.sort();
        let (mut stored, mut cruns, mut escs) = (Vec::new(), Vec::new(), Vec::new());
        let (mut w0314, mut ends, mut frames_of) = (Vec::new(), Vec::new(), Vec::new());
        // The facts of the item report them.
        let mut late_diags = Vec::new();
        for c in clauses {
            let (_, _, u, r, (st, (c_at, c_during))) = emit_clause(
                &ClosureCx {
                    a,
                    p,
                    sums,
                    cycles: &cycles,
                    seed: crate::analysis::State::new(),
                    escapes: &[],
                    task_ids: &tasks,
                },
                &mut ClosureOut {
                    tys: &mut tys,
                    facts: &mut facts,
                    roots: &mut roots,
                    vars: &vars,
                    holders: &mut holders,
                    uniq: &mut uniq,
                    table: &mut table,
                    stored: &mut stored,
                    runs: &mut cruns,
                    escapes: &mut escs,
                    w0314: &mut w0314,
                    late: &mut late_diags,
                    task_ends: &mut ends,
                    task_frames: &mut frames_of,
                    waits: &mut closure_waits,
                    task_effects: &mut closure_task_effects,
                    turns: &mut clause_turns,
                },
                (&mut hx, &frames, &splices),
                c,
            )
            .map_err(|e| unsupported(&e))?;
            // A function value that the clause puts into a place of a maker
            // can hold a parameter or a local of the clause, as in
            // [`emit_parts`].
            if let Some(m) = made.as_mut() {
                m.join(&u);
            }
            // A run of a value of the interface in a clause is `many`: the
            // clause runs at each perform of its operation.
            clause_hows.extend(crate::analysis::tasks::clause_tasks(
                r.iter().map(|(r, _)| r),
            ));
            runs.extend(r);
            clause_started.extend(st);
            clause_at.extend(c_at.into_iter().map(|x| (c, x)));
            clause_inherited.extend(c_during);
        }
        // The clauses of the handlers outside the closure run at the node
        // that runs the closure: not in these facts.
        hx.runs.retain(|r| comp.contains(&r.clause));
        hx.stop_uses = handlers::stop_uses(p, &tys, sums, &table, &hx.runs);
        let late = handlers::project(
            &handlers::Tables {
                p,
                tys: &tys,
                roots: &roots,
                vars: &vars,
                table: &table,
            },
            &mut facts,
            &hx,
        );
        hx.op_places.clause_changes = late.clause_changes();
        owned_locals(&mut facts, &roots, &vars);
        rests = handlers::continuations(
            &handlers::Tables {
                p,
                tys: &tys,
                roots: &roots,
                vars: &vars,
                table: &table,
            },
            &mut facts,
            &hx,
            &late,
        )
        .map_err(|e| unsupported(&e))?;
        handlers::late_uses(&mut facts, &hx, &late);
        // The summary has the places that a clause makes invalid. The reads
        // that `clause_stale` gives back are errors of the body itself: the
        // check of the item has them.
        let clause_holds = holders.clause_holds(&facts);
        handlers::clause_stale(
            &handlers::Tables {
                p,
                tys: &tys,
                roots: &roots,
                vars: &vars,
                table: &table,
            },
            &mut facts,
            &hx,
            &clause_holds,
            &late,
        );
    } else {
        owned_locals(&mut facts, &roots, &vars);
    }
    runs_after(&mut runs, &cycles);
    let slot_holds = holders.slot_holds(&facts);
    let left = (&slot_holds, &return_nodes(&table, cb, body)[..]);
    let own_nodes = add_aborts(&table, &mut runs);
    kept_runs(
        &mut facts,
        (p, &tys, &roots),
        &table,
        &mut hx,
        &mut runs,
        left,
    );
    lost_runs(&facts, (p, &tys, &roots), &mut hx.op_places, &mut runs);
    let stale = slot_holds.stale(
        &facts,
        &return_nodes(&table, cb, body),
        &slot_changes(&facts),
        &|_| false,
    );
    let stale_again = slot_holds.stale_again(
        &facts,
        &[en],
        &return_nodes(&table, cb, body),
        &slot_changes(&facts),
    );
    let self_read = slot_holds.self_read(&facts, en, &facts.mutates_at, &hx.self_reads);
    let inner_uses = gret::inner_uses(&runs);
    mark_ret_changed(
        &gret::changed_keys(&facts, &roots, (&closure_run_reads, &closure_run_lends)),
        &mut runs,
    );
    let mut self_kept = self_kept(&facts, &closure_run_lends);
    self_kept.extend(task_pairs(&facts));
    self_kept.extend(call_pairs(&facts));
    let caller_kept = caller_pairs(&mut facts, (p, &table), &mut roots, &hx);
    let mut late_reads = capture_reads(p, &mut tys, (&facts, &roots, cb));
    late_reads.extend(param_reads(p, &mut tys, (&facts, &roots, cb)));
    let waiting = Waiting {
        p,
        tys: &tys,
        at: &hx.runs,
    };
    self_kept.extend(kept_by_reads(
        &facts,
        &late_reads,
        &closure_run_lends,
        &waiting,
        (
            &waiting.ops(&hx.op_places.acts, &table),
            &mut hx.op_places.kept,
        ),
        &mut runs,
    ));
    one_value_pairs(p, &mut tys, (&facts, &roots), &mut self_kept);
    changed_first(&facts, &table, &hx.runs, p, &mut hx.op_places, &runs);
    set_nodes(&mut runs, own_nodes);
    unsure_runs(
        &facts,
        en,
        &return_nodes(&table, cb, body),
        &abort_exit_nodes(&table, cb, body),
        &caught_nodes(p, &table, &facts),
        &mut runs,
    );
    let rebind_nodes = rebind_nodes(p, &table, cb);
    let joins = crate::analysis::tasks::must_joins(
        &facts.cfg_edge,
        en,
        &return_nodes(&table, cb, body),
        &hx.iface_joins,
        false,
    );
    let abort_joins = crate::analysis::tasks::must_joins(
        &facts.cfg_edge,
        en,
        &abort_exit_nodes(&table, cb, body),
        &hx.iface_joins,
        true,
    );
    // The tasks that run while the closure body runs a value of its
    // interface (`Run::during`, stage R0e fix).
    // A run of a value in a clause of the closure runs at the nodes that run
    // the clause (stage R0e fix 4).
    let closure_clause_run_at = handlers::clause_run_at(p, &table, &hx, &clause_at);
    // The values of the interface that clauses of local handlers run while
    // a task of the closure body runs (plan stage R0z Z9c-A, C1).
    let mut more = crate::analysis::tasks::clause_with(
        &facts,
        &closure_task_runs,
        &handlers::clause_perform_run_at((p, &tys, &table), &hx, &clause_at),
    );
    let mut code = handlers::clause_slot_code(
        (p, &tys, &table),
        &facts,
        &hx,
        &clause_at,
        &closure_waits.slots,
    );
    more.append(&mut code.with);
    crate::analysis::tasks::add_with(&mut closure_hows, &closure_task_runs, &more);
    crate::analysis::tasks::add_places(&mut closure_hows, &closure_task_runs, &code.places);
    closure_waits.slots.append(&mut code.slots);
    crate::analysis::tasks::add_waits(
        &mut closure_hows,
        &facts,
        &closure_task_runs,
        &closure_waits,
        &hx.cap_performs,
        &perform_sites(&hx, &facts, &table),
    );
    // The code of the clauses, as in the function (hole hunt round 25).
    let closure_aparts = closure_aparts.with_clauses(&hx.runs.iter().map(|r| r.node).collect());
    let more = crate::analysis::tasks::task_hows(
        &facts,
        &closure_task_runs,
        &closure_plain_at,
        &[],
        &closure_aparts,
    );
    crate::analysis::tasks::add_same(&mut closure_hows, &more);
    closure_hows.extend(crate::analysis::tasks::maker_hows(
        &facts,
        &closure_maker_runs,
        &closure_run_at,
        &hx.join_nodes,
    ));
    crate::analysis::tasks::add_inner(&mut closure_hows, &closure_inner_hows);
    closure_hows.append(&mut clause_hows);
    let own_run_at = closure_run_at.len();
    let closure_run_at: Vec<(u32, bool, weft_facts::NodeId)> = closure_run_at
        .into_iter()
        .chain(closure_clause_run_at)
        .collect();
    let closure_inherited: Vec<crate::analysis::tasks::Inherited> = closure_inherited
        .into_iter()
        .chain(clause_inherited)
        .collect();
    // After the facts of the clauses: the escapes of their operations are in
    // the facts now.
    let closure_before = match table.first(cb, weft_ir::BlockId(0), 0) {
        Some(start) => before_runs(
            &facts,
            start,
            &closure_run_at,
            &closure_before_at,
            &cap_nodes(&hx),
            &closure_before_in,
        ),
        // No node of the entry block: hold each value that the body runs
        // (fail closed).
        None => closure_run_at.iter().map(|&(j, c, _)| (j, c)).collect(),
    };
    // The results that the closure holds across the values that it runs (hole
    // hunt round 30), as in the function.
    let held_results = {
        let mut more: Vec<gret::RunAt> = closure_run_at.iter().skip(own_run_at).copied().collect();
        more.extend(&hx.inner_run_at);
        more.extend(handlers::clause_run_at(p, &table, &hx, &hx.inner_clause_at));
        more.extend(clause_at.iter().chain(&hx.inner_clause_at).map(|x| x.1));
        let mut in_tasks: Vec<gret::RunAt> = Vec::new();
        for &(t, param, capture, _) in closure_task_runs.iter().chain(&hx.inner_task_runs) {
            let at = facts.spawned_at.iter().chain(&facts.joined_at);
            in_tasks.extend(at.filter(|x| x.0 == t).map(|x| (param, capture, x.1)));
        }
        let own: Vec<gret::RunAt> = closure_run_at.iter().take(own_run_at).copied().collect();
        rest_runs(&rests, &own, &in_tasks, &mut more);
        let calls = table.instructions();
        gret::held_results(
            &facts,
            &roots,
            (&own, &returns),
            &gret::More {
                runs: &more,
                tasks: &in_tasks,
                inner_uses: &inner_uses,
                aparts: &closure_aparts,
                nodes: &calls,
                value_calls: &hx.value_calls,
            },
            (&hx.gret_puts, &hx.gret_up),
        )
    };
    // The nodes of the clauses too: a task that the clause starts runs while
    // the clause runs the value, and the rest of the clause is code after it.
    let closure_after: Vec<(u32, bool, weft_facts::NodeId)> = closure_run_at
        .iter()
        .copied()
        .chain(clause_at.iter().map(|&(_, x)| x))
        .collect();
    let closure_after = with_aborts(&table, closure_after);
    // The tasks of a scope of the maker that run while the closure runs a
    // value (hole hunt round 26).
    let closure_inherited: Vec<crate::analysis::tasks::Inherited> =
        crate::analysis::tasks::maker_during(
            &facts,
            &hx.maker_uses,
            &closure_after,
            &hx.join_nodes,
        )
        .into_iter()
        .chain(closure_inherited)
        .collect();
    let closure_during = crate::analysis::tasks::run_during(
        &facts,
        &closure_after,
        &closure_inherited,
        &clause_task_ids(&hx.wait_tasks),
    );
    let closure_during = crate::analysis::tasks::places_after(
        &facts,
        &closure_after,
        &closure_task_runs,
        &landings(p, &table),
        (&closure_run_lends, &copies(&table)),
        closure_during,
    );
    let closure_during = crate::analysis::tasks::add_during(closure_during, hx.given_up.clone());
    let closure_during = crate::analysis::tasks::add_during(
        closure_during,
        crate::analysis::tasks::given_values(
            &facts,
            &closure_run_lends,
            &given_runs(&table, &hx.given_values, &closure_run_at),
        ),
    );
    let closure_during =
        crate::analysis::tasks::add_over(closure_during, caller_over(&facts, &roots, &caller_kept));
    let closure_during = crate::analysis::tasks::add_over(
        closure_during,
        gret::held_over(
            &facts,
            &roots,
            (&closure_after, &returns),
            (&hx.gret_puts, &inner_uses, &table.instructions()),
        ),
    );
    let ret_linear = crate::analysis::summarize::ret_linear(p, &tys, &returns, cb);
    let mut made_kept: Vec<crate::analysis::apply::Pair> = closure_made_kept
        .into_iter()
        .chain(hx.inner_kept.iter().copied())
        .collect();
    one_value_pairs(p, &mut tys, (&facts, &roots), &mut made_kept);
    let mut sum = crate::analysis::summarize::closure(
        p,
        &tys,
        sums,
        &facts,
        &roots,
        cb,
        &aborts,
        &crate::analysis::summarize::FnParts {
            self_kept: &self_kept,
            caller_kept: &caller_kept,
            made_kept: &made_kept,
            runs: &runs,
            returns: &returns,
            stale: &stale,
            stale_again: &stale_again,
            self_read: &self_read,
            code_multi: false,
            // A run of a value that the closure, a clause of it or a callee
            // does not know (plan stage R0i-b).
            code_unknown: closure_unknown || hx.clause_unknown || !hx.unknown_runs_at.is_empty(),
            dup_args: &hx.dup_args,
            op_places: &hx.op_places,
            caller_muts: !hx.caller_muts_at.is_empty()
                || !caller_changes(&facts, &roots).is_empty(),
            caller_reads: crate::analysis::apply::ops_give_refs(&tys)
                && !reads_caller(&facts, &roots, &hx.caller_reads_at).is_empty(),
            run_nodes: &run_nodes,
            run_multi: &run_multi,
            lends: &own_lends,
            made: made.as_ref(),
            rebind_nodes: &rebind_nodes,
            cap_performs: &hx.cap_performs,
            cap_callers: &hx.cap_callers,
            cap_given: &hx.cap_given,
            row_only_at: &hx.row_only_at,
            row_muts_at: &hx.row_muts_at,
            perform_sites: &perform_sites(&hx, &facts, &table),
            joins: &joins,
            abort_joins: &abort_joins,
            then_runs: &closure_then,
            before_runs: &closure_before,
            task_hows: &closure_hows,
            during: &closure_during,
            maker_uses: &hx.maker_uses,
            code_opaque: &closure_opaque,
            task_effects: &closure_task_effects,
            waits: &closure_waits,
        },
    );
    sum.ret.linear = ret_linear;
    sum.held_results = held_results;
    let mut closure_turn_at = closure_turn_at;
    closure_turn_at.extend(handlers::clause_turns(
        p,
        &table,
        &hx,
        &facts,
        &clause_turns,
    ));
    let turns = crate::analysis::tasks::turns(&facts, &closure_turn_at);
    crate::analysis::tasks::set_turns(&mut sum.runs, &turns);
    for (of, before) in crate::analysis::tasks::follows(&facts, &closure_after) {
        for r in sum
            .runs
            .iter_mut()
            .filter(|r| (r.param, r.capture) == of && !r.result)
        {
            r.follows.insert(before);
        }
    }
    // The tasks that the body starts in a scope of its maker (part
    // `tasks`, plan stage F19): a node that runs the closure starts them.
    // A task of a scope inside the closure body (stage R0e) starts and
    // ends in the run of the closure: it is no task of the part `tasks`.
    let mut started: Vec<u32> = started
        .into_iter()
        .chain(clause_started)
        .filter(|&s| {
            let s = weft_ir::SpawnId(s);
            !handlers::owned_site(p, cb, s) && !handlers::owned_by_value(p, cb, &site_scopes, s)
        })
        .collect();
    started.sort_unstable();
    started.dedup();
    sum.ret.tasks = ret_tasks(&returns, (cb, body.ret), &started);
    // The values of the interface that a task of the part `tasks` runs
    // (`TaskHow::tasks`, stage R0f): the task can run them after the node
    // that runs the closure.
    for &(site, param, capture, _) in &closure_maker_runs {
        if !started.contains(&site) {
            continue;
        }
        if let Some(r) = sum
            .runs
            .iter_mut()
            .find(|r| r.param == param && r.capture == capture && !r.result)
        {
            if !r.how.tasks.contains(&site) {
                r.how.tasks.push(site);
                r.how.tasks.sort_unstable();
            }
        }
    }
    // The tasks that a `join` of the body, or of a value that it runs, ends
    // before the body returns.
    let exits = return_nodes(&table, cb, body);
    let landed = landings(p, &table);
    sum.tasks_ended = started
        .iter()
        .copied()
        .filter(|&site| {
            let mut runs = hx
                .run_starts
                .iter()
                .filter(|(s, _, _)| *s == site)
                .peekable();
            if runs.peek().is_some() {
                return runs.all(|&(_, ended, n)| {
                    ended && !crate::analysis::tasks::reaches(&facts.cfg_edge, n, &landed)
                });
            }
            let of = |ps: &[(weft_ir::SpawnId, weft_facts::NodeId)]| {
                ps.iter()
                    .filter(|(s, _)| s.0 == site)
                    .map(|&(_, n)| n)
                    .collect()
            };
            crate::analysis::tasks::ended_before(
                &facts.cfg_edge,
                &of(&hx.spawn_nodes),
                &of(&hx.join_nodes),
                &exits,
            )
        })
        .collect();
    sum.tasks = started;
    Ok(sum)
}

/// Adds to `more` the runs of `own`, `more` and `in_tasks` that the rest of a
/// handled body does (`rests`), at its `Resume` node: a `resume` runs each
/// value that the rest runs.
fn rest_runs(
    rests: &handlers::Rests,
    own: &[gret::RunAt],
    in_tasks: &[gret::RunAt],
    more: &mut Vec<gret::RunAt>,
) {
    for (r, nodes) in rests {
        let at = own.iter().chain(more.iter()).chain(in_tasks);
        let in_rest: Vec<gret::RunAt> = at
            .filter(|x| nodes.contains(&x.2))
            .map(|x| (x.0, x.1, *r))
            .collect();
        more.extend(in_rest);
    }
}

/// The spawn sites of `started` (part `tasks` of a closure body) whose
/// handle `_0` (`ret`) holds at each state of `returns`, while no other
/// value holds it and the site is not lost (part `ret.tasks`, follow-up
/// F19.3, E-3). Each task of such a site that the run starts and that still
/// runs at the end of the run has its handle in the result.
fn ret_tasks(
    returns: &[crate::analysis::State],
    ret: (weft_ir::BodyId, weft_ir::LocalId),
    started: &[u32],
) -> Vec<u32> {
    use crate::analysis::tasks::held_tasks;
    if returns.is_empty() {
        return Vec::new();
    }
    started
        .iter()
        .copied()
        .filter(|&s| {
            let site = weft_ir::SpawnId(s);
            returns
                .iter()
                .any(|st| st.value(ret, &[]).flat().tasks.contains(&site))
                && returns.iter().all(|st| {
                    !st.lost_tasks().contains(&site)
                        && !held_tasks(st, Some((ret, &[]))).contains(&site)
                })
        })
        .collect()
}

/// The nodes of closure body `cb` where it gives a capture a whole new value
/// (`summarize::whole_capture`), with the index of the capture: the node of
/// an assignment, and the `Ret` node of a call that gives its result to the
/// capture.
fn rebind_nodes(
    p: &weft_ir::Program,
    table: &nodes::NodeTable,
    cb: weft_ir::BodyId,
) -> Vec<(u32, weft_facts::NodeId)> {
    let mut out = Vec::new();
    let (Some((_, decl)), Some(b)) = (p.closure_of(cb), p.body(cb)) else {
        return out;
    };
    let key = |block, at, phase| nodes::NodeKey {
        body: cb,
        block,
        at,
        phase,
        dest: nodes::NORMAL,
    };
    for (i, blk) in b.blocks.iter().enumerate() {
        let block = weft_ir::BlockId(u32::try_from(i).unwrap_or(u32::MAX));
        for (j, s) in blk.stmts.iter().enumerate() {
            if let weft_ir::StmtKind::Assign(q, _) = &s.kind {
                let k = crate::analysis::summarize::whole_capture(b, decl, q);
                let n = table.get(key(
                    block,
                    u32::try_from(j).unwrap_or(u32::MAX),
                    nodes::Phase::Main,
                ));
                if let (Some(k), Some(n)) = (k, n) {
                    out.push((k, n));
                }
            }
        }
        if let weft_ir::TermKind::Call { dest, .. } = &blk.term.kind {
            let k = crate::analysis::summarize::whole_capture(b, decl, dest);
            let n = table.get(key(block, nodes::TERM, nodes::Phase::Ret));
            if let (Some(k), Some(n)) = (k, n) {
                out.push((k, n));
            }
        }
    }
    out
}

/// The facts of closure body `cb`, instantiated (`docs/ir.md` 6.5): its
/// nodes, from a node `closure entry` where its parameters and its captures
/// bind, in the tables of the component. Its `Kept` captures are the places
/// of the variables of the maker (`alpha::Roots::instantiate`), and the
/// analysis starts from the state `seed` of the maker, so the facts see the
/// aliases between the captures. Returns the entry node and the join of the
/// states that a closure of the body can see.
///
/// # Errors
///
/// The errors of α and of the analysis.
fn emit_closure(
    cx: &ClosureCx<'_>,
    out: &mut ClosureOut<'_, '_>,
    (cb, unit): (weft_ir::BodyId, &[weft_ir::BodyId]),
    fhx: &mut crate::analysis::clause::Handlers,
) -> Result<(weft_facts::NodeId, crate::analysis::State, Vec<InnerClause>), alpha::AlphaError> {
    let p = cx.p;
    out.roots.instantiate(cb);
    let body = p
        .bodies
        .get(cb.index())
        .ok_or_else(|| alpha::AlphaError::BadPlace("no body".to_string()))?;
    // A closure body with handlers inside (stage R0d): its handled bodies
    // splice into it, and its clauses are components of its facts, as for
    // a function body.
    let nested = unit.len() > 1;
    let frames = if nested {
        frames::Frames::of_bodies(p, out.tys, cx.sums, unit)
    } else {
        frames::Frames::of_body(p, out.tys, cx.sums, cb)
    };
    let sp = weft_facts::Span {
        lo: body.origin.span.lo,
        hi: body.origin.span.hi,
    };
    let en = out
        .facts
        .add_ir_node(sp, "closure entry", "closure entry", "");
    let splices = handlers::Splices::new(p, unit);
    let spliced = if nested { splices.of(cb) } else { vec![cb] };
    for &b in &spliced {
        out.table.add_body(p, out.tys, b, out.facts, &frames);
    }
    if nested {
        for &b in &spliced {
            out.table.splice(p, out.facts, b, &frames);
        }
    }
    if let Some(first) = out.table.first(cb, body.entry, nodes::NORMAL) {
        out.facts.cfg_edge.push((en, first));
    }
    let mut known: std::collections::BTreeSet<(weft_ir::BodyId, weft_ir::BlockId)> = spliced
        .iter()
        .flat_map(|&b| {
            frames::row_multi_nodes(p, out.tys, cx.sums, b)
                .into_iter()
                .map(move |x| (b, x))
        })
        .collect();
    out.table
        .row_reentry_edges(p, out.facts, cb, &known.iter().copied().collect::<Vec<_>>());
    clause_row_edges(
        out.table, p, out.tys, cx.sums, out.facts, &frames, cb, &spliced,
    );
    let mut params = decls::closure_params(p, out.tys, out.facts, out.roots, cb)?;
    entry_fields(p, out.tys, out.facts, out.roots, out.holders, (cb, en));
    // The function values that are parameters of the closure itself.
    let own_fns: std::collections::BTreeSet<crate::analysis::FnVal> = params
        .entry
        .iter()
        .flat_map(|(_, v)| v.top.fns.iter().cloned())
        .collect();
    // The parameter seeds (stage RCODE-P1, issue #101): a parameter of
    // function type starts with the values that the run sites of the
    // closure give it, as a capture starts with the value of its source.
    if let Some((c, _)) = p.closure_of(cb) {
        for (l, v) in &mut params.entry {
            let Some(i) = body.params.iter().position(|x| x == l) else {
                continue;
            };
            let Some(k) = i.checked_sub(1).and_then(|k| u32::try_from(k).ok()) else {
                continue;
            };
            if let Some(seed) = fhx.param_seeds.get(&(c, k)) {
                v.join(seed);
            }
        }
    }
    let mut hx = crate::analysis::clause::Handlers::default();
    hx.escapes = cx.escapes.to_vec();
    hx.seed_ok = fhx.seed_ok.clone();
    hx.seed_given = fhx.seed_given.clone();
    let mut cycles = cx.cycles.clone();
    if nested {
        cycles.add_handlers(p, unit, &frames);
    }
    let (env, states) = loop {
        let r = {
            let mut acx = crate::analysis::Cx {
                p,
                tys: out.tys,
                facts: out.facts,
                roots: out.roots,
                sums: cx.sums,
                cycles: &cycles,
                hx: &mut hx,
            };
            let env = env_value(&mut acx, cb, Some(&cx.seed))?;
            let mut init = cx.seed.clone();
            for (l, v) in &params.entry {
                init.write(crate::analysis::transfer::key(p, cb, *l)?, &[], v.clone());
            }
            if let Some(&e) = body.params.first() {
                init.write((cb, e), &[], env.clone());
            }
            let states = crate::analysis::run(&mut acx, cb, init)?;
            (env, states)
        };
        let new = new_rows(&hx, &mut known);
        let rows_comp: &[weft_ir::BodyId] = if nested { unit } else { &[cb] };
        if new.is_empty() && !hx.waiting.stale {
            real_row_cycles(&mut cycles, p, rows_comp, &hx);
            break r;
        }
        row_cycles(&mut cycles, p, rows_comp, &hx, &new);
        out.table.row_reentry_edges(p, out.facts, cb, &new);
        hx = fresh_handlers(&mut hx);
    };
    out.table.again_nodes(p, out.facts, &hx.again_spawns);
    out.table
        .late_slot_nodes(p, out.facts, &frames, &hx.late_slots);
    hx.task_ids = cx.task_ids.clone();
    let mut em = templates::Em {
        p,
        sema: &cx.a.program,
        tys: out.tys,
        facts: out.facts,
        roots: out.roots,
        vars: out.vars,
        holders: out.holders,
        body: cb,
        cleanup: false,
        ret_places: None,
        uniq: out.uniq,
        skip_s: None,
        taken: Vec::new(),
        sums: cx.sums,
        cycles: &cycles,
        stored: Vec::new(),
        at: (weft_ir::BlockId(0), 0),
        returns: Vec::new(),
        runs: Vec::new(),
        kept: Vec::new(),
        code_multi: false,
        code_unknown: false,
        run_nodes: Vec::new(),
        run_multi: Vec::new(),
        own_lends: Vec::new(),
        run_lends: Vec::new(),
        run_reads: Vec::new(),
        value_lends: Vec::new(),
        copy_lends: Vec::new(),
        run_writes: std::collections::BTreeSet::new(),
        task_runs: Vec::new(),
        task_with: Vec::new(),
        second: std::collections::BTreeMap::new(),
        made_kept: Vec::new(),
        inner_hows: Vec::new(),
        ifaces: None,
        maker_site: None,
        maker_runs: Vec::new(),
        maker_at: std::collections::BTreeSet::new(),
        run_at: Vec::new(),
        then_runs: Vec::new(),
        before_runs: Vec::new(),
        before_at: Vec::new(),
        run_during: Vec::new(),
        turn_at: Vec::new(),
        in_task: None,
        in_task_self: false,
        unself: std::collections::BTreeSet::new(),
        code_opaque: Vec::new(),
        task_nodes: Vec::new(),
        late_nodes: Vec::new(),
        wait_nodes: Vec::new(),
        abort_starts: Vec::new(),
        waits: crate::analysis::tasks::WaitRaw::default(),
        started: Vec::new(),
        task_effects: std::collections::BTreeSet::new(),
        w0314: Vec::new(),
        task_end_list: Vec::new(),
        task_frames: Vec::new(),
        last: None,
        runtime_starts: false,
        aborts: std::collections::BTreeSet::new(),
        union: Some(crate::analysis::State::new()),
        sites: None,
        temp_src: std::collections::HashMap::new(),
        hx: &mut hx,
    };
    templates::closure_entry(&mut em, en, &params.entry, &env)?;
    emit_blocks(&mut em, out.table, &frames, &states, body)?;
    // The tasks that the closure body starts in a scope of its maker (plan
    // stage F19): their later values and the end of their kept variables.
    if !em.hx.task_ids.is_empty() {
        templates::task_ends(&mut em);
    }
    out.w0314.append(&mut em.w0314);
    out.task_ends.append(&mut em.task_end_list);
    out.task_frames.append(&mut em.task_frames);
    out.stored.append(&mut em.stored);
    let returns = std::mem::take(&mut em.returns);
    for &(i, capture, n) in &em.run_at {
        if !capture && own_fns.contains(&crate::analysis::FnVal::Param(i)) {
            fhx.any_run_at.insert(n);
        }
    }
    fhx.inner_run_at.append(&mut em.run_at);
    fhx.inner_task_runs.append(&mut em.task_runs);
    let union = em.union.take().unwrap_or_default();
    // The clauses of the handlers inside the closure body (stage R0d), from
    // the states of the analysis of the closure body. A clause has a lower
    // id than the clauses inside it.
    let mut inner = Vec::new();
    if nested {
        let mut clauses: Vec<weft_ir::BodyId> = unit
            .iter()
            .copied()
            .filter(|&b| {
                p.body(b)
                    .is_some_and(|x| matches!(x.kind, weft_ir::BodyKind::Clause(..)))
            })
            .collect();
        clauses.sort();
        for c in clauses {
            let ccx = ClosureCx {
                a: cx.a,
                p,
                sums: cx.sums,
                cycles: &cycles,
                seed: crate::analysis::State::new(),
                escapes: &[],
                task_ids: cx.task_ids,
            };
            let (entry, stored, union, _runs, (_started, (at, _during))) =
                emit_clause(&ccx, out, (&mut hx, &frames, &splices), c)?;
            fhx.inner_clause_at.extend(at.into_iter().map(|x| (c, x)));
            inner.push(InnerClause {
                body: c,
                entry,
                stored,
                union,
            });
        }
    }
    out.late.extend(kept_escapes(
        p,
        out.tys,
        out.facts,
        out.roots,
        unit,
        (&returns, &hx.clause_returns),
    ));
    // The runs of clauses at the performs of the body through a captured
    // capability (plan stage F16): `handlers::project` of the component
    // gives them the code of the clause.
    out.runs.append(&mut hx.runs);
    // The tasks that run past the end of a run or of a stopped `join`: the
    // passes over the whole facts of the component read them.
    fhx.rest_tasks.append(&mut hx.rest_tasks);
    fhx.stopped_joins.append(&mut hx.stopped_joins);
    // The capabilities that leave their handler that this body found (W0313
    // at the `handle`).
    for e in std::mem::take(&mut hx.escapes) {
        if !cx.escapes.contains(&e) && !out.escapes.contains(&e) {
            out.escapes.push(e);
        }
    }
    // The scopes of the spawns that do not name their scope, and the ends of
    // the scopes (stage R0e): the function joins such a task at the end of
    // its scope when the facts of the component are whole.
    for (site, r) in std::mem::take(&mut hx.site_scopes) {
        let have = fhx.site_scopes.entry(site).or_default();
        have.scopes.extend(r.scopes);
        have.other |= r.other;
    }
    fhx.scope_waits.append(&mut hx.scope_waits);
    fhx.scope_unwinds.append(&mut hx.scope_unwinds);
    // The references that the copies of the frames of this body hold at its
    // `Copy` nodes: `handlers::project`, `handlers::frame_vars` and
    // `handlers::replaced_refs` of the component check them.
    fhx.copy_groups.append(&mut hx.copy_groups);
    fhx.rc_splits.append(&mut hx.rc_splits);
    fhx.clause_copies.append(&mut hx.clause_copies);
    fhx.frame_refs.append(&mut hx.frame_refs);
    fhx.frame_vars.append(&mut hx.frame_vars);
    // What the callees of this body change before an operation: a clause of
    // the function that runs at a node of this body sees it. The same for
    // the places that a callee gives to an operation, and the references that
    // it keeps across one (hole hunt round 29).
    let ops = std::mem::take(&mut hx.op_places);
    fhx.inner_ops.at.extend(ops.at);
    fhx.inner_ops.kept.extend(ops.kept);
    fhx.inner_ops.read.extend(ops.read);
    fhx.inner_ops.first.extend(ops.first);
    fhx.inner_ops.run_changes.extend(ops.run_changes);
    // The parameter seeds that the runs in this body give (stage RCODE-P1).
    for (key, seed) in std::mem::take(&mut hx.param_seeds) {
        fhx.param_seeds.entry(key).or_default().join(&seed);
    }
    // The capabilities of the handlers in the table of this body, and the
    // handlers whose clauses its performs through a captured capability can
    // run (stage O97, issue #97): the fact oracle reads them (A5). No fact
    // and no check changes.
    fhx.all_caps
        .extend(hx.ids.iter().map(|(&h, &(_, c))| (h, c)));
    if let Some(weft_ir::BodyKind::Closure(c)) = p.bodies.get(cb.index()).map(|b| b.kind) {
        for &(n, k, _) in &hx.cap_performs {
            if let Some(h) = crate::analysis::clause::capture_handler(p, c, k) {
                for s in crate::analysis::clause::serving_all(p, out.tys, h).0 {
                    if !fhx.cap_runs.contains(&(n, s)) {
                        fhx.cap_runs.push((n, s));
                    }
                }
            }
        }
    }
    // A closure with no handler of its own has rows too: its calls run the
    // clauses of the handlers of the maker (hole hunt round 25).
    merge_handlers(fhx, hx);
    Ok((en, union, inner))
}

/// A clause inside a closure body (stage R0d): what [`emit_closure`] gives
/// back for it.
struct InnerClause {
    /// The clause body.
    body: weft_ir::BodyId,
    /// Its entry node.
    entry: weft_facts::NodeId,
    /// Its stores (`handlers::map_stored`).
    stored: Vec<templates::Stored>,
    /// The join of its states: the seed of the closures that it makes.
    union: crate::analysis::State,
}

/// Adds the tables of the handlers inside a closure body (`from`, stage
/// R0d) to the tables of the handlers of the function (`into`): the passes
/// over the clauses of the component (`handlers::project`,
/// `handlers::continuations`, `handlers::map_stored`) read them. A handler
/// has one id in the facts: an id that `into` has stays.
fn merge_handlers(
    into: &mut crate::analysis::clause::Handlers,
    mut from: crate::analysis::clause::Handlers,
) {
    into.runs.append(&mut from.runs);
    into.resumes.append(&mut from.resumes);
    into.scope_resumes.append(&mut from.scope_resumes);
    for (h, x) in std::mem::take(&mut from.ids) {
        into.ids.entry(h).or_insert(x);
    }
    into.ends.append(&mut from.ends);
    into.landings.append(&mut from.landings);
    into.wait_copies.append(&mut from.wait_copies);
    into.wait_tasks.append(&mut from.wait_tasks);
    into.run_starts.append(&mut from.run_starts);
    into.maker_uses.append(&mut from.maker_uses);
    into.spawn_nodes.append(&mut from.spawn_nodes);
    into.join_nodes.append(&mut from.join_nodes);
    into.w0314_bodies.append(&mut from.w0314_bodies);
    into.cap_performs.append(&mut from.cap_performs);
    into.cap_callers.append(&mut from.cap_callers);
    into.cap_given.append(&mut from.cap_given);
    into.row_only_at.append(&mut from.row_only_at);
    into.row_muts_at.append(&mut from.row_muts_at);
    into.perform_counts.append(&mut from.perform_counts);
    into.maybe_runs.append(&mut from.maybe_runs);
    into.repeat_runs.append(&mut from.repeat_runs);
    into.certain_runs.append(&mut from.certain_runs);
    into.later_runs.append(&mut from.later_runs);
    into.lost_at.append(&mut from.lost_at);
    into.result_moves.append(&mut from.result_moves);
    into.over_at.append(&mut from.over_at);
    into.any_run_at.append(&mut from.any_run_at);
    into.self_reads.append(&mut from.self_reads);
    into.early_aborts.append(&mut from.early_aborts);
    into.ret_aborts.append(&mut from.ret_aborts);
    into.land_uses.append(&mut from.land_uses);
    into.stop_uses.append(&mut from.stop_uses);
    into.after_runs.append(&mut from.after_runs);
    into.maker_cap_nodes.append(&mut from.maker_cap_nodes);
    into.all_caps.append(&mut from.all_caps);
    into.cap_runs.append(&mut from.cap_runs);
    into.gret_up.append(&mut from.gret_up);
    into.inner_task_runs.append(&mut from.inner_task_runs);
    into.gret_puts.append(&mut from.gret_puts);
    into.value_calls.append(&mut from.value_calls);
}

/// The bodies of each closure body of the component `comp` (stage R0d):
/// the closure body first, then each handled body, clause and scope body
/// whose [`alpha::unit_root`] is the closure body, in the order of their
/// ids.
fn closure_units(
    p: &weft_ir::Program,
    comp: &[weft_ir::BodyId],
) -> std::collections::BTreeMap<weft_ir::BodyId, Vec<weft_ir::BodyId>> {
    let mut out: std::collections::BTreeMap<weft_ir::BodyId, Vec<weft_ir::BodyId>> = comp
        .iter()
        .copied()
        .filter(|&b| p.closure_of(b).is_some())
        .map(|b| (b, vec![b]))
        .collect();
    let mut rest: Vec<weft_ir::BodyId> = comp
        .iter()
        .copied()
        .filter(|&b| p.closure_of(b).is_none())
        .collect();
    rest.sort();
    rest.dedup();
    for b in rest {
        if let Some(v) = alpha::unit_closure(p, b).and_then(|cb| out.get_mut(&cb)) {
            v.push(b);
        }
    }
    out
}

/// What [`emit_clause`] gives back: the entry node of the clause, its
/// stores, the join of its states (the seed of the closures that it makes)
/// and the runs of function values of the interface in it.
type ClauseOut = (
    weft_facts::NodeId,
    Vec<templates::Stored>,
    crate::analysis::State,
    Vec<(crate::analysis::transfer::RunOf, bool)>,
    (Vec<u32>, ClauseDuring),
);

/// The runs `run_at` that no task of the body does (`Em::maker_at`).
fn plain_at(
    run_at: &[(u32, bool, weft_facts::NodeId)],
    maker_at: &std::collections::BTreeSet<(u32, bool, weft_facts::NodeId)>,
) -> Vec<(u32, bool, weft_facts::NodeId)> {
    let mut out = run_at.to_vec();
    out.retain(|x| !maker_at.contains(x));
    out
}

/// The runs of values of the interface in a clause (`Em::run_at`, by its
/// nodes) and the places of the tasks of callees that run while the clause
/// runs a value (`Em::run_during`), stage R0e fix 4.
type ClauseDuring = (
    Vec<(u32, bool, weft_facts::NodeId)>,
    Vec<crate::analysis::tasks::Inherited>,
);

/// Each place behind a reference parameter of body `body`, or behind a
/// reference that it captures, that holds a reference with no stated place
/// gets a heap slot
/// ([`holders::Holders::param_slot`], hole hunt round 19).
fn param_slots(
    p: &weft_ir::Program,
    tys: &mut weft_ir::TyTable,
    facts: &mut FnFacts,
    roots: &mut alpha::Roots,
    holders: &mut holders::Holders,
    body: weft_ir::BodyId,
) {
    let Some(b) = p.bodies.get(body.index()) else {
        return;
    };
    let sp = weft_facts::Span {
        lo: b.origin.span.lo,
        hi: b.origin.span.hi,
    };
    for i in 0..u32::try_from(b.params.len()).unwrap_or(u32::MAX) {
        for q in alpha::param_refs(p, tys, facts, roots, body, i) {
            holders.param_slot(facts, q, sp);
        }
    }
    for q in alpha::capture_refs(p, tys, facts, roots, body) {
        holders.param_slot(facts, q, sp);
    }
}

/// The place fields of the structs behind the parameters of body `body` have
/// a value from the entry on: each gets a heap slot
/// ([`holders::Holders::entry_slot`]) that node `at`, the entry, binds.
fn entry_fields(
    p: &weft_ir::Program,
    tys: &mut weft_ir::TyTable,
    facts: &mut FnFacts,
    roots: &mut alpha::Roots,
    holders: &mut holders::Holders,
    (body, at): (weft_ir::BodyId, weft_facts::NodeId),
) {
    let Some(b) = p.bodies.get(body.index()) else {
        return;
    };
    let sp = weft_facts::Span {
        lo: b.origin.span.lo,
        hi: b.origin.span.hi,
    };
    for i in 0..u32::try_from(b.params.len()).unwrap_or(u32::MAX) {
        for s in alpha::param_fields(p, tys, facts, roots, body, i) {
            holders.entry_slot(facts, (s.at, &s.refs), (at, sp));
        }
        // The objects of an `Rc` that the parameter reaches.
        let Some(t) = b
            .params
            .get(i as usize)
            .and_then(|l| b.locals.get(l.index()))
            .map(|d| d.ty)
        else {
            continue;
        };
        for x in alpha::rc_targets(tys, t) {
            if !alpha::loose_fields(tys, roots, x).is_empty() {
                for s in alpha::group_fields(tys, facts, roots, x) {
                    holders.entry_slot(facts, (s.at, &s.refs), (at, sp));
                }
            }
            // The references with no stated place that the callers put into
            // the objects (hole hunt round 19).
            for s in alpha::group_refs(tys, facts, roots, x) {
                holders.entry_slot(facts, (s.at, &s.refs), (at, sp));
            }
        }
    }
}

/// The facts of clause body `cb` (plan stage F14): its nodes (with the
/// handled bodies that splice into it), from a node `clause entry` where its
/// parameters and its continuation bind, in the tables of the component.
/// The parameters of the clause have `Param` roots of the `Arg` kind (a
/// perform maps them onto its arguments, `handlers::project`), and the
/// analysis starts from the join of the states at the performs that run the
/// clause (`crate::analysis::clause::Info::seeds`). Returns the entry node.
///
/// # Errors
///
/// The errors of α and of the analysis.
fn emit_clause(
    cx: &ClosureCx<'_>,
    out: &mut ClosureOut<'_, '_>,
    (hx, frames, splices): (
        &mut crate::analysis::clause::Handlers,
        &frames::Frames,
        &handlers::Splices,
    ),
    cb: weft_ir::BodyId,
) -> Result<ClauseOut, alpha::AlphaError> {
    let p = cx.p;
    let body = p
        .bodies
        .get(cb.index())
        .ok_or_else(|| alpha::AlphaError::BadPlace("no body".to_string()))?;
    let weft_ir::BodyKind::Clause(h, op) = body.kind else {
        return Err(alpha::AlphaError::BadPlace("not a clause".to_string()));
    };
    let spliced = splices.of(cb);
    for &b in &spliced {
        out.table.add_body(p, out.tys, b, out.facts, frames);
    }
    for &b in &spliced {
        out.table.splice(p, out.facts, b, frames);
    }
    // The re-entry edges after a node of the clause that can wait at a
    // `multi` operation of a handler of a caller (stage R0k-c2): from each
    // `Return` of the function (or closure) that the clause runs below.
    let mut waits = false;
    if let Some(root) = handlers::clause_chain(p, cb).and_then(|c| c.last().copied()) {
        let rows: Vec<(weft_ir::BodyId, weft_ir::BlockId)> = spliced
            .iter()
            .flat_map(|&b| {
                frames::row_multi_nodes(p, out.tys, cx.sums, b)
                    .into_iter()
                    .map(move |x| (b, x))
            })
            .collect();
        waits = !rows.is_empty();
        out.table.row_reentry_edges(p, out.facts, root, &rows);
        clause_row_edges(
            out.table, p, out.tys, cx.sums, out.facts, frames, root, &spliced,
        );
    }
    // The re-entry edges of the nodes of the clause that a later `resume` of
    // a local `multi` handler runs again (C8, stage R0k-c2).
    out.table
        .clause_reentry_edges(p, out.facts, frames, &spliced);
    let sp = weft_facts::Span {
        lo: body.origin.span.lo,
        hi: body.origin.span.hi,
    };
    let en = out
        .facts
        .add_ir_node(sp, "clause entry", "clause entry", "");
    if let Some(first) = out.table.first(cb, body.entry, nodes::NORMAL) {
        out.facts.cfg_edge.push((en, first));
    }
    let params = decls::clause_params(p, out.tys, out.facts, out.roots, cb)?;
    entry_fields(p, out.tys, out.facts, out.roots, out.holders, (cb, en));
    let mut entry = params.entry.clone();
    let states = {
        let seed = hx
            .info(h)
            .and_then(|i| i.seeds.get(&cb))
            .cloned()
            .unwrap_or_default();
        // Each parameter points into its own root and into the places of
        // the arguments of the nodes that run the clause (plan stage F15):
        // a value that the clause puts into a place of the site has places
        // of the site there.
        let given = hx
            .info(h)
            .and_then(|i| i.params.get(&cb))
            .cloned()
            .unwrap_or_default();
        let mut acx = crate::analysis::Cx {
            p,
            tys: out.tys,
            facts: out.facts,
            roots: out.roots,
            sums: cx.sums,
            cycles: cx.cycles,
            hx: &mut *hx,
        };
        let mut init = seed;
        for (i, (l, v)) in params.entry.iter().enumerate() {
            let mut v = v.clone();
            if let Some(g) = given.get(i) {
                // The places of the arguments, and the function values that
                // a perform gives (O3-7, plan stage F16).
                let gv = g.flat();
                let mut a = crate::analysis::AbsVal::refs(gv.refs);
                a.fns = gv.fns;
                a.linear = gv.linear;
                a.empty = gv.empty;
                v.join(&crate::analysis::Tree::leaf(a));
                // The entry node: a linear function value of a perform is a
                // linear value of the parameter (W0601 at its end).
                if let Some((_, ev)) = entry.get_mut(i) {
                    let mut lin = crate::analysis::AbsVal::plain();
                    lin.linear = gv.linear;
                    lin.empty = gv.empty;
                    lin.fns = g.flat().fns;
                    // A function value has no `Param` root (`decls::clause_params`):
                    // the parameter points into the places that its
                    // environment refers to. A run after the `resume` uses it
                    // (W0301 if a place is gone). A `resume` of a `multi`
                    // operation runs a copy of the frames of the handled body:
                    // the places in the frames stay.
                    if !lin.fns.is_empty() {
                        let multi = crate::analysis::clause::op_multi(p, acx.tys, h, op);
                        let hb = p.handlers.get(h.index()).map(|d| d.handled);
                        lin.refs = g.flat().refs;
                        lin.refs.retain(|&q| {
                            !multi || !in_copied_frames(p, (acx.facts, acx.roots), hb, q)
                        });
                    }
                    ev.join(&crate::analysis::Tree::leaf(lin));
                }
            }
            init.write(crate::analysis::transfer::key(p, cb, *l)?, &[], v);
        }
        if let Some((k, _)) = body.kont {
            init.write(
                (cb, k),
                &[],
                crate::analysis::Tree::leaf(crate::analysis::AbsVal::plain()),
            );
        }
        crate::analysis::run(&mut acx, cb, init)?
    };
    out.table.again_nodes(p, out.facts, &hx.again_spawns);
    out.table
        .late_slot_nodes(p, out.facts, frames, &hx.late_slots);
    let mut em = templates::Em {
        p,
        sema: &cx.a.program,
        tys: out.tys,
        facts: out.facts,
        roots: out.roots,
        vars: out.vars,
        holders: out.holders,
        body: cb,
        cleanup: false,
        ret_places: None,
        uniq: out.uniq,
        skip_s: None,
        taken: Vec::new(),
        sums: cx.sums,
        cycles: cx.cycles,
        stored: Vec::new(),
        at: (weft_ir::BlockId(0), 0),
        returns: Vec::new(),
        runs: Vec::new(),
        kept: Vec::new(),
        code_multi: false,
        code_unknown: false,
        run_nodes: Vec::new(),
        run_multi: Vec::new(),
        own_lends: Vec::new(),
        run_lends: Vec::new(),
        run_reads: Vec::new(),
        value_lends: Vec::new(),
        copy_lends: Vec::new(),
        run_writes: std::collections::BTreeSet::new(),
        task_runs: Vec::new(),
        task_with: Vec::new(),
        second: std::collections::BTreeMap::new(),
        made_kept: Vec::new(),
        inner_hows: Vec::new(),
        ifaces: None,
        maker_site: None,
        maker_runs: Vec::new(),
        maker_at: std::collections::BTreeSet::new(),
        run_at: Vec::new(),
        then_runs: Vec::new(),
        before_runs: Vec::new(),
        before_at: Vec::new(),
        run_during: Vec::new(),
        turn_at: Vec::new(),
        in_task: None,
        in_task_self: false,
        unself: std::collections::BTreeSet::new(),
        code_opaque: Vec::new(),
        task_nodes: Vec::new(),
        late_nodes: Vec::new(),
        wait_nodes: Vec::new(),
        abort_starts: Vec::new(),
        waits: crate::analysis::tasks::WaitRaw::default(),
        started: Vec::new(),
        task_effects: std::collections::BTreeSet::new(),
        w0314: Vec::new(),
        task_end_list: Vec::new(),
        task_frames: Vec::new(),
        last: None,
        runtime_starts: false,
        aborts: std::collections::BTreeSet::new(),
        union: Some(crate::analysis::State::new()),
        sites: None,
        temp_src: std::collections::HashMap::new(),
        hx,
    };
    handlers::clause_entry(&mut em, en, &entry)?;
    if waits {
        handlers::fn_params_bind(&mut em, &entry)?;
    }
    emit_blocks(&mut em, out.table, frames, &states, body)?;
    // A run of a value that the clause does not know is a run of the body
    // that has the handler (plan stage R0i-b).
    em.hx.clause_unknown |= em.code_unknown;
    // The stores of the clause name the places of its parameters: they map
    // onto the places of the arguments after the projection
    // (`handlers::map_stored`).
    let stored = std::mem::take(&mut em.stored);
    let returns = std::mem::take(&mut em.returns);
    em.hx.clause_returns.insert(cb, returns);
    let task_runs = std::mem::take(&mut em.task_runs);
    em.hx.inner_task_runs.extend(task_runs);
    let union = em.union.take().unwrap_or_default();
    let waits = waits_of_calls(std::mem::take(&mut em.waits), out.table);
    out.waits.add(waits);
    out.task_effects.append(&mut em.task_effects);
    out.turns
        .extend(std::mem::take(&mut em.turn_at).into_iter().map(|t| (cb, t)));
    out.w0314.append(&mut em.w0314);
    out.task_ends.append(&mut em.task_end_list);
    out.task_frames.append(&mut em.task_frames);
    // The runs of function values of the interface in the clause: the
    // function runs them at each perform of the operation, so more than
    // once (class D-CLAUSE-RUNS of stage F17).
    let runs = std::mem::take(&mut em.runs)
        .into_iter()
        .map(|(r, _)| (r, true))
        .collect();
    // The spawn sites of the tasks that the clause starts (stage R0e fix 2):
    // in a closure body, a task of a scope of the maker is a task of the part
    // `tasks` of the closure.
    let started = std::mem::take(&mut em.started);
    let during = (
        std::mem::take(&mut em.run_at),
        std::mem::take(&mut em.run_during),
    );
    Ok((en, stored, union, runs, (started, during)))
}

/// The facts of one component and the tables that map its IR to them
/// ([`components`]).
#[derive(Clone, Debug)]
pub struct Component {
    /// The index of the entry body in [`Analysis::bodies`].
    pub index: usize,
    /// The entry body of the component.
    pub entry: weft_ir::BodyId,
    /// The facts, as the checker gets them in the `ir` pipeline.
    pub facts: FnFacts,
    /// The tables.
    pub emitted: Emitted,
    /// The summary of the function of the entry body, from the fixpoint of
    /// the call graph (the `with` check of the fact oracle, plan stage R0z
    /// Z9c-A, C7). `None` for a body with no function or no summary.
    pub summary: Option<crate::analysis::Summary>,
}

/// The facts of each component of a program in scope, with the tables that
/// map its IR to them: the input of the fact oracle of the interpreter
/// (`docs/ir.md` 8.5).
///
/// The summaries are the fixpoint of the call graph, as in [`emit`]. Each
/// component is made again with them, so the node ids are the ids of the
/// facts that the checker reads. A body with no IR has no component.
///
/// # Errors
///
/// Returns [`Unsupported`] for the first body that the fact generator does
/// not support (the program is not in scope).
///
/// A run outside the handler of a capability of a user effect
/// (`clause::note_pending_escape`) does not make the facts less than full: a
/// perform through such a capability whose handler is not on the stack of
/// the task stops the run (plan stage DEADCAP, ADR 0017), and the facts go
/// on after the run node. So they have
/// more paths than the run. The verdict of such a program needs a W0313 or
/// a W0314 of the handler (stage R0g, [`emit_each`]).
pub fn components(a: &Analysis, built: &Built) -> Result<Vec<Component>, Unsupported> {
    components_with(a, built, true, true)
}

/// The program that the `ir` pipeline checks first (issue #175).
///
/// It is the program of the builder `built`, or the program with the site
/// copies (`instantiate::instantiate_sites`) if the program has a closure
/// that gets them and the facts of that program are full. The one
/// choice for `run`, [`components_built`] and [`reasons`], so the fact
/// oracle runs the program that the check uses.
pub fn site_view(a: &Analysis, built: Built) -> Built {
    // Issue #184: a new closure for each argument use of a closure that
    // would get no seed (`seeds::split_arg_uses`), if the facts of that
    // program are full.
    if let Some(program) = seeds::split_arg_uses(&built.program, &built.tys) {
        let split = Built {
            program,
            ..built.clone()
        };
        let view = site_copies(a, split);
        let full = components_with(a, &view, true, false).is_ok();
        let _ = crate::analysis::clause::take_pending();
        let _ = crate::analysis::clause::take_z1_sink();
        if full {
            return view;
        }
    }
    site_copies(a, built)
}

/// The program `built` with the site copies of issue #175, if the program
/// has a closure that gets them and the facts of that program are full
/// ([`site_view`]).
fn site_copies(a: &Analysis, built: Built) -> Built {
    let closures = seeds::site_closures(&built.program, &built.tys);
    let Some(inst) = instantiate::instantiate_sites(&built, closures) else {
        return built;
    };
    let res = components_with(a, &inst.built, true, false);
    if std::env::var_os("WEFT_INST_DEBUG").is_some() {
        if let Err(u) = &res {
            eprintln!("site view: not full: {u}");
        }
    }
    let full = res.is_ok();
    let _ = crate::analysis::clause::take_pending();
    let _ = crate::analysis::clause::take_z1_sink();
    if full {
        inst.built
    } else {
        built
    }
}

/// The function items of the IR of `built` that only code of the program
/// can call: a function of the root unit that is not a library (plan stage
/// R0z O97B, class U1). A copy of a function (an id that the builder did not
/// give) is not in the set.
fn closed_fns(a: &Analysis, built: &Built) -> std::collections::BTreeSet<weft_ir::FnId> {
    a.decls
        .iter()
        .filter(|d| !d.library)
        .filter_map(|d| d.func.and_then(|f| built.fns.get(&f).copied()))
        .collect()
}

/// True if a run outside handler `h` of `built` keeps its facts from being
/// full: the handler handles a standard effect, or the perform is in a copy
/// of the fact generator (`copy`, `clause::in_copy`). Then a perform
/// through the capability of `h` when its mark is not on the stack of the
/// task goes to the other handlers of the frame or to the runtime. Else
/// the run stops there (plan stage DEADCAP, ADR 0017).
fn escape_not_full(a: &Analysis, built: &Built, h: weft_ir::HandlerId, copy: bool) -> bool {
    copy || built
        .program
        .handlers
        .get(h.index())
        .and_then(|d| a.program.effects.get(d.effect.index()))
        .is_none_or(|e| e.is_std)
}

/// The components of [`components`]. With `first` (the program of the
/// builder) a program whose only notes are the markers of the self form of
/// plan stage R0z C10 is in scope, as in [`run`] (R-SELF-ALONE,
/// `clause::alone`); the copies of a callee or of a continuation take the
/// notes of main.
///
/// With `escapes_full`, a run outside the handler of a capability of a user
/// effect does not refuse the program ([`components`]). The choice of a view of the program
/// ([`site_view`], the copies of [`components_built`]) refuses it, as
/// before plan stage DEADCAP: so the checker keeps its view. A perform in a
/// copy of the fact generator, or a handler of a standard effect, refuses
/// it in each case ([`escape_not_full`]).
fn components_with(
    a: &Analysis,
    built: &Built,
    first: bool,
    escapes_full: bool,
) -> Result<Vec<Component>, Unsupported> {
    let _ = crate::analysis::clause::take_pending();
    let _ = crate::analysis::clause::take_pending_escapes();
    let _closed = frames::ClosedFns::enter(closed_fns(a, built));
    let out = components_of(a, built);
    // A construct that the facts do not model (stage R0g): the fact oracle
    // checks nothing.
    let raw = crate::analysis::clause::take_pending_raw();
    let pending = if first && out.is_ok() {
        crate::analysis::clause::alone(raw)
    } else {
        crate::analysis::clause::main_list(raw)
    };
    let escapes = crate::analysis::clause::take_pending_escapes_copy();
    let _ = crate::analysis::clause::take_kept();
    let out = out?;
    if let Some(u) = pending.into_iter().next() {
        return Err(u);
    }
    if escapes
        .iter()
        .any(|&(h, _, copy)| !escapes_full || escape_not_full(a, built, h, copy))
    {
        return Err(Unsupported {
            group: Group::D,
            reason: CAP_LEAVES.to_string(),
        });
    }
    Ok(out)
}

/// The program that the `ir` pipeline checks, and the facts of each of its
/// components (as [`components`]).
///
/// For a program that needs copies of callees at their calls (stage R0k-a,
/// [`instantiate`]), it is the program with the copies. The fact oracle
/// runs that program.
///
/// # Errors
///
/// As [`components`], for the program that it gives.
pub fn components_built(
    a: &Analysis,
    built: Built,
) -> (Built, Result<Vec<Component>, Unsupported>) {
    let built = site_view(a, built);
    let first = components(a, &built);
    let Err(u) = &first else {
        return (built, first);
    };
    // A `resume` of a captured continuation: the copies of stage R0k-c1, as
    // `run` makes them (`kont_view`).
    if u.reason == crate::analysis::clause::KONT_CAPTURED {
        let Some(inst) = instantiate::instantiate_kont_for(&built, binary_main(a)) else {
            return (built, first);
        };
        let covered: std::collections::BTreeSet<weft_ir::BodyId> = inst
            .covered
            .iter()
            .filter_map(|c| inst.built.program.closures.get(c.index()).map(|d| d.body))
            .collect();
        // A program with no kont copy, but with a handled body with a resume
        // point of a clause (plan stage R0z Z4 Part B), takes the program of
        // the records too.
        if covered.is_empty() && inst.built.program.resume_handles.is_empty() {
            return (built, first);
        }
        let second = {
            let _weak = inst
                .weak_ok
                .then(crate::analysis::transfer::WeakRowOps::enter);
            let _covered = crate::analysis::clause::KontCovered::enter(covered);
            components_with(a, &inst.built, false, false)
        };
        return match second {
            Ok(x) => (inst.built, Ok(x)),
            Err(_) => (built, first),
        };
    }
    // A program whose only pending reason is a perform whose rest of the
    // handled body the facts do not find: the copies of plan stage R0z Z3,
    // part f, as `run` makes them (`rest_view`).
    let rest = copy_reasons(&u.reason);
    let Some(inst) = (instantiate::wanted(u) || rest)
        .then(|| instantiate::instantiate(&built))
        .flatten()
    else {
        // The part view (plan stage R0z Z6 Part C), as `run` takes it.
        if instantiate::wanted(u) {
            if let Some(x) = part_components(a, &built, None) {
                return x;
            }
        }
        return (built, first);
    };
    // A run outside the handler of a capability of a user effect, whose
    // perform is not in a copy, does not refuse the copies: `run` takes them
    // when the W0313 is reported (plan stage DEADCAP).
    let second = {
        let _weak = inst
            .weak_ok
            .then(crate::analysis::transfer::WeakRowOps::enter);
        components_with(a, &inst.built, false, true)
    };
    // The part view (plan stage R0z Z6 Part C), as `run` takes it: before
    // the view of the closure runs.
    if second.is_err() && instantiate::wanted(u) {
        if let Some(x) = part_components(a, &built, Some(&inst)) {
            return x;
        }
    }
    // The view of the copies of the closure runs (plan stage R0z C16), as
    // `run` takes it: only for a reason of the copies of the callees whose
    // facts with those copies are not full, and only if its facts are full.
    // The check of the view decides (`weft_check::driver`; plan stage R0zrm
    // removed the refusal R-WERR).
    if second.is_err() && instantiate::wanted(u) {
        if let Some(w) = weak_inst(&built) {
            let third = {
                let _weak = w.weak_ok.then(crate::analysis::transfer::WeakRowOps::enter);
                components_with(a, &w.built, true, false)
            };
            if third.is_ok() {
                return (w.built, third);
            }
        }
    }
    (inst.built, second)
}

/// The components with full facts of the program that the `ir` pipeline
/// checks: those of [`components_built`]. If it gives none, the components
/// of [`components_split`] that are not outside.
///
/// # Errors
///
/// As [`components_built`], if [`components_split`] gives no components.
pub fn full_components(a: &Analysis, built: Built) -> (Built, Result<Vec<Component>, Unsupported>) {
    let (b, comps) = components_built(a, built);
    if comps.is_ok() {
        return (b, comps);
    }
    let Some(split) = components_split(a) else {
        return (b, comps);
    };
    let full = split
        .components
        .into_iter()
        .filter(|c| !split.outside.contains_key(&c.index))
        .collect();
    (split.built, Ok(full))
}

/// The reason of a run of a capability outside its handler that no
/// diagnostic reports (stage R0g, `clause::note_pending_escape`).
pub const CAP_LEAVES: &str = "a capability that leaves its handler (stage F17)";

/// The components of a program whose facts are not full only at some
/// components ([`components_split`]).
#[derive(Clone, Debug)]
pub struct Split {
    /// The program of the components: the program that the `ir` pipeline
    /// checks first ([`site_view`]).
    pub built: Built,
    /// The facts of each component, as [`components`] gives them.
    pub components: Vec<Component>,
    /// The components whose facts are not full, as the index of the entry
    /// body in [`Analysis::bodies`], with the reason.
    pub outside: std::collections::BTreeMap<usize, String>,
}

/// The components of a program that [`components`] refuses only for
/// constructs with no full facts (stage R0g), with the components that
/// these constructs touch.
///
/// The emit of each component ([`emit_parts`], in the inference of the
/// summaries and after it) notes its own constructs with no full facts
/// (`clause::note_pending`). A log gives each note to its component
/// (`clause::NoteLog`). A component is outside if:
///
/// - its emit noted a construct;
/// - it reaches such a component through a call, a function item as a
///   value or an `on abort` function (`reaching`): the summary of the
///   callee can be wrong.
///
/// A run outside the handler of a capability of a user effect
/// (`clause::note_pending_escape`) keeps no component out: the run stops at
/// the perform (plan stage DEADCAP, ADR 0017), and the facts go on after the
/// run node. For a standard effect the component of the run and the
/// component of the `handle` are outside, as for a construct.
///
/// The other components have full facts: the facts of a component come from
/// its own bodies and the summaries of its callees.
///
/// `None` if [`components`] gives the program (all facts are full), if a
/// body has no full facts for another reason (a body that the fact generator
/// does not support), if a note comes from no emit of a component (it is a
/// note of the whole program), if the handler of a run outside the handler
/// of a standard effect has no component, or if a note is a marker of plan stage R0z C10, NREF
/// or RCODE-P3 (a marker is a note of main).
pub fn components_split(a: &Analysis) -> Option<Split> {
    let s = components_splits(a)?;
    Some(s.kont.unwrap_or(s.first))
}

/// The two splits of [`components_split`].
#[derive(Clone, Debug)]
pub struct Splits {
    /// The split of the program whose facts are the `ir` facts of the
    /// program ([`IrFacts`], `Scope::pending`).
    pub first: Split,
    /// The split of the program with the copies of stage R0k-c1
    /// ([`Pending::copy_part`]), if the program gets them (`kont_split`).
    pub kont: Option<Split>,
}

/// The split of the program whose facts are the `ir` facts, and the split
/// of the program with the copies of stage R0k-c1 ([`Splits`]).
///
/// The check reads the facts of one of these two programs
/// (`weft_check::check_analysis`). The W0708 of each function with no full
/// facts must come from the split of the facts that the check reads, else
/// a function can look clean on facts that are not full.
///
/// `None` as [`components_split`].
pub fn components_splits(a: &Analysis) -> Option<Splits> {
    let built = site_view(a, irbuild::build(a));
    let u = match split_of(a, &built, false) {
        Ok(split) => {
            let (components, outside) = split?;
            let kont = kont_split(a, &built, &outside);
            return Some(Splits {
                first: Split {
                    built,
                    components,
                    outside,
                },
                kont,
            });
        }
        Err(u) => u,
    };
    // A body that the fact generator does not support with the program of
    // the builder: `run` takes the copies of the callees (stage R0k-a), if
    // the reason asks for them.
    if !instantiate::wanted(&u) {
        return None;
    }
    let inst = instantiate::instantiate(&built)?;
    let (components, outside) = split_of(a, &inst.built, inst.weak_ok).ok()??;
    Some(Splits {
        first: Split {
            built: inst.built,
            components,
            outside,
        },
        kont: None,
    })
}

/// The split of the program of `built` with the copies of stage R0k-c1
/// ([`kont_view`], [`Pending::copy_part`]), if each component outside the
/// split `outside` of `built` has no full facts only for a `resume` of a
/// captured continuation, and the program gets copies. The check reads the
/// facts of these copies first (`weft_check::check_analysis`), so the
/// components of the copies are the components of the check. A component
/// whose emit with the copies notes no construct has full facts.
fn kont_split(
    a: &Analysis,
    built: &Built,
    outside: &std::collections::BTreeMap<usize, String>,
) -> Option<Split> {
    let kont = format!(
        "the body has no full facts: {}",
        crate::analysis::clause::KONT_CAPTURED
    );
    let callee = "a callee has no full facts: ";
    if !outside
        .values()
        .all(|r| *r == kont || r.starts_with(callee))
    {
        return None;
    }
    let inst = instantiate::instantiate_kont_for(built, binary_main(a))?;
    let covered: std::collections::BTreeSet<weft_ir::BodyId> = inst
        .covered
        .iter()
        .filter_map(|c| inst.built.program.closures.get(c.index()).map(|d| d.body))
        .collect();
    if covered.is_empty() && inst.built.program.resume_handles.is_empty() {
        return None;
    }
    let (components, outside) = {
        let _covered = crate::analysis::clause::KontCovered::enter(covered);
        split_of(a, &inst.built, inst.weak_ok).ok()??
    };
    if !outside
        .values()
        .all(|r| *r == kont || r.starts_with(callee))
    {
        return None;
    }
    Some(Split {
        built: inst.built,
        components,
        outside,
    })
}

/// The components of a program, and the components with no full facts
/// with the reason ([`Split`]).
type SplitParts = (Vec<Component>, std::collections::BTreeMap<usize, String>);

/// The components of program `built` and the components with no full
/// facts ([`components_split`]). `weak` is the weak form of the copies
/// (`instantiate::Instantiated::weak_ok`).
///
/// # Errors
///
/// The reason of the first body that the fact generator does not support.
fn split_of(a: &Analysis, built: &Built, weak: bool) -> Result<Option<SplitParts>, Unsupported> {
    use crate::analysis::clause::{self, Noted};
    use std::collections::{BTreeMap, BTreeSet};
    let _ = clause::take_pending_raw();
    let _ = clause::take_pending_escapes();
    let (comps, log) = {
        let log = clause::NoteLog::enter();
        let _weak = weak.then(crate::analysis::transfer::WeakRowOps::enter);
        let _closed = frames::ClosedFns::enter(closed_fns(a, built));
        let comps = components_of(a, built);
        (comps, log.notes())
    };
    let raw = clause::take_pending_raw();
    let escapes = clause::take_pending_escapes_copy();
    let _ = clause::take_kept();
    let components = comps?;
    // A program with full facts: `components` gives it. A run outside the
    // handler of a capability of a user effect stops there (plan stage
    // DEADCAP): the facts stay full ([`components`]).
    if clause::alone(raw).is_empty()
        && escapes
            .iter()
            .all(|&(h, _, copy)| !escape_not_full(a, built, h, copy))
    {
        return Ok(None);
    }
    // The entry of the component of each body.
    let mut owner: BTreeMap<weft_ir::BodyId, usize> = BTreeMap::new();
    for (i, e) in built.entries.iter().enumerate() {
        if let Outcome::Built(entry) = e.outcome {
            for b in component(built, entry) {
                owner.insert(b, i);
            }
        }
    }
    let mut why: BTreeMap<usize, String> = BTreeMap::new();
    let late = late::late_konts(&built.program);
    let mut skipped = false;
    for (at, n) in log {
        // A note of no emit is a note of the whole program, and a marker is
        // a note of main.
        let Some(i) = at else { return Ok(None) };
        match n {
            // The facts have a node for the second run of code of a caller,
            // so the facts of this component are full (program 84).
            Noted::Construct(r) if r == clause::CODE_FRAME => skipped = true,
            Noted::Construct(r) => {
                if clause::is_marker(&r) {
                    return Ok(None);
                }
                why.entry(i).or_insert(r);
            }
            // Rule R-LATE (`late`): the `resume` of such a closure runs only
            // after the end of its clause, so the weak facts are full.
            Noted::Kont(src) => {
                if late::is_late(&built.program, &late, src) {
                    skipped = true;
                    continue;
                }
                why.entry(i)
                    .or_insert_with(|| clause::KONT_CAPTURED.to_string());
            }
            // A run outside the handler of a capability of a user effect:
            // the run stops at the perform (plan stage DEADCAP), and the
            // facts go on after the run node, so they stay full. A standard
            // effect keeps the other handlers of the frame and the runtime.
            Noted::Escape(h, copy) if !escape_not_full(a, built, h, copy) => {}
            Noted::Escape(h, _) => {
                why.entry(i).or_insert_with(|| CAP_LEAVES.to_string());
                // A handler with no known component: no component is sure.
                let site = built.program.handlers.get(h.index()).map(|d| d.site);
                let Some(&j) = site.and_then(|b| owner.get(&b)) else {
                    return Ok(None);
                };
                why.entry(j).or_insert_with(|| CAP_LEAVES.to_string());
            }
        }
    }
    if why.is_empty() {
        // Each note is a closure of rule R-LATE: each component has full
        // facts.
        return Ok(skipped.then(|| (components, BTreeMap::new())));
    }
    let failed: BTreeSet<usize> = why.keys().copied().collect();
    let (reach, _) = reaching(a, built, &failed);
    let outside = reach
        .into_iter()
        .map(|i| {
            let r = why.get(&i).map_or_else(
                || {
                    let first = why.values().next().map_or("", String::as_str);
                    format!("a callee has no full facts: {first}")
                },
                |r| format!("the body has no full facts: {r}"),
            );
            (i, r)
        })
        .collect();
    Ok(Some((components, outside)))
}

/// The program of the part view and its components (plan stage R0z Z6 Part
/// C), if `run` takes the part view: the facts of the view of main `main`
/// are not full, and those of the part view are ([`part_view`]). So the
/// fact oracle runs the program that the check uses.
fn part_components(
    a: &Analysis,
    built: &Built,
    main: Option<&instantiate::Instantiated>,
) -> Option<(Built, Result<Vec<Component>, Unsupported>)> {
    let s = Scope::default();
    if main.is_some_and(|m| view_emit(a, m, &s, false, emit).is_some()) {
        return None;
    }
    let (inst, _) = part_view(a, built, &s, false, emit)?;
    let comps = {
        let _weak = inst
            .weak_ok
            .then(crate::analysis::transfer::WeakRowOps::enter);
        components(a, &inst.built)
    };
    Some((inst.built, comps))
}

/// The components of [`components`].
fn components_of(a: &Analysis, built: &Built) -> Result<Vec<Component>, Unsupported> {
    // The run nodes of clauses that can resume more than once, as in
    // `emit_each` (plan stage R0z Z7): the facts are the facts of the check.
    let rows = frames::ClauseDynRows::enter();
    let dests = frames::ValueDests::enter();
    let inf = infer_rows(a, built, &rows, &dests);
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let mut tables = Vec::new();
    for (i, e) in built.entries.iter().enumerate() {
        let Outcome::Built(entry) = e.outcome else {
            continue;
        };
        if let Some(Err(u)) = inf.facts.get(&i) {
            return Err(u.clone());
        }
        let Some(f) = facts.get_mut(i) else {
            continue;
        };
        let emitted = emit_parts(a, built, &inf.sums, i, entry, f)?;
        let summary = built
            .program
            .fns
            .iter()
            .position(|d| d.body == Some(entry))
            .and_then(|k| u32::try_from(k).ok())
            .and_then(|k| inf.sums.get(weft_ir::FnId(k)).ok().cloned());
        tables.push((i, entry, emitted, summary));
    }
    Ok(tables
        .into_iter()
        .filter_map(|(index, entry, emitted, summary)| {
            let facts = facts.get(index)?.clone();
            Some(Component {
                index,
                entry,
                facts,
                emitted,
                summary,
            })
        })
        .collect())
}

/// The W0204 store check (`docs/ir.md` 6.9): a reference into a local, a
/// temporary or a by-value parameter that the body puts behind a reference
/// parameter or into an `rc` object. The local ends at the return, and the
/// caller keeps the reference. One diagnostic for each place that gets the
/// reference and each local, at the span of the node, as the old lowering
/// (`check_stored_behind`).
///
/// A reference through a whole local handle that can be a copy of a handle
/// of the object that gets it (`templates::Stored::maybe_same`, `let d =
/// c.clone()`) is W0204 too (stage R0c): the facts cannot tell if the two
/// handles are handles of the same object, and the object of the local
/// handle can go away at the return.
fn stored_behind(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    facts: &FnFacts,
    roots: &alpha::Roots,
    (entry, body): (weft_ir::BodyId, &weft_ir::Body),
    stored: &[templates::Stored],
) -> Vec<Diagnostic> {
    use weft_syntax::diag::Code;
    let mut out = Vec::new();
    let mut seen: Vec<(String, weft_facts::RootId)> = Vec::new();
    for st in stored {
        let Some(into_root) = facts.places.get(st.into.index()).map(|i| i.root) else {
            continue;
        };
        let into = match roots.role(into_root) {
            Some(alpha::Role::Param(b, i) | alpha::Role::Held(b, i)) => format!(
                "behind the parameter `{}`",
                crate::analysis::transfer::param_name(p, b, i)
            ),
            Some(alpha::Role::Group) => {
                let name = facts
                    .roots
                    .get(into_root.index())
                    .map_or_else(String::new, |r| r.name.clone());
                format!("into an `rc` object of type `{name}`")
            }
            // `fn f(m: fn() -> &Vec<&u64>) { let w = [1]; m().push(&w[0]) }`
            // (hole hunt round 35). For the result of a parameter of a clause,
            // the code that performs the operation has the place.
            Some(alpha::Role::Gret(i, capture)) => {
                if !crate::analysis::transfer::gives_refs(p, tys, entry, (i, capture)) {
                    continue;
                }
                let name = p.closure_of(entry).filter(|_| capture).map_or_else(
                    || crate::analysis::transfer::param_name(p, entry, i),
                    |(c, _)| alpha::capture_name(p, c, i),
                );
                format!("behind the result of `{name}`")
            }
            _ => continue,
        };
        for &r in &st.refs {
            let Some(root) = facts.places.get(r.index()).map(|i| i.root) else {
                continue;
            };
            // A whole local handle of the object that gets the store: the
            // reference goes away with the object (`templates::rc_handles`).
            if st.same.contains(&r) {
                continue;
            }
            // A whole local handle that can be a copy of a handle of the
            // object: the facts cannot tell if the object is the same, so
            // the check reports it as a handle of another object (stage
            // R0c).
            let copy = st.maybe_same.contains(&r);
            // A reference into a local, or into the cell of a local that a
            // closure captures `ByRef` (a closure that captures the local,
            // stage F13).
            let (key, cell) = match roots.role(root) {
                Some(alpha::Role::Local(key)) => (key, false),
                Some(alpha::Role::Cell(key)) => (key, true),
                // A reference into a local of a callee that a call gives a
                // clause (plan stage F15, `clause::given`) or a closure
                // (hole hunt round 19): the local ends at the end of the
                // call.
                Some(alpha::Role::Frame(_)) => {
                    if seen.contains(&(into.clone(), root)) {
                        continue;
                    }
                    seen.push((into.clone(), root));
                    let msg = format!(
                        "`{}` puts a reference into `{}` {into}: a local of a callee goes out of scope at the end of the call",
                        facts.name,
                        facts.place(r).display
                    );
                    let span = weft_syntax::ast::Span {
                        lo: st.span.lo,
                        hi: st.span.hi,
                    };
                    let mut diag = Diagnostic::error(Code::W0204, msg, span);
                    diag.unit = body.origin.span.unit as usize;
                    out.push(diag);
                    continue;
                }
                _ => continue,
            };
            if seen.contains(&(into.clone(), root)) {
                continue;
            }
            seen.push((into.clone(), root));
            let d = p
                .bodies
                .get(key.0.index())
                .and_then(|b| b.locals.get(key.1.index()));
            let name = d.map_or_else(String::new, |d| alpha::local_text(tys, d));
            let what = match d.map(|d| d.kind) {
                Some(weft_ir::LocalKind::Temp(_)) => "a temporary value".to_string(),
                Some(weft_ir::LocalKind::Param(_)) => {
                    format!("the by-value parameter `{name}`")
                }
                _ => format!("the local `{name}`"),
            };
            let shown = facts.place(r).display.clone();
            let msg = if cell {
                format!(
                    "`{}` puts a closure that captures `{name}` {into}: {what} goes out of scope at the return",
                    facts.name
                )
            } else if copy {
                format!(
                    "`{}` puts a reference into `{shown}` {into}: {what} goes out of scope at the return, and the checker cannot tell if `{name}` is a handle of that object",
                    facts.name
                )
            } else {
                format!(
                    "`{}` puts a reference into `{shown}` {into}: {what} goes out of scope at the return",
                    facts.name
                )
            };
            let span = weft_syntax::ast::Span {
                lo: st.span.lo,
                hi: st.span.hi,
            };
            let mut diag = Diagnostic::error(Code::W0204, msg, span);
            diag.unit = body.origin.span.unit as usize;
            out.push(diag);
        }
    }
    out
}

/// Where a closure that leaves a body is ([`kept_escapes`]).
#[derive(Clone, Copy)]
enum Into {
    /// In the result.
    Result,
    /// Behind a place of the interface.
    Place(PlaceId),
    /// In a variable of the maker.
    Var(crate::analysis::Key),
}

/// The W0204 check of the `Kept` captures of a closure that leaves the
/// body (stage F13, the `late_stores` of the old lowering): a closure that
/// the function gives back, or puts into a heap slot of an interface place,
/// shares the cell of each variable that it keeps, so it sees the value of
/// the variable at the return. A reference there into a local of the
/// component goes out of scope at the return. The value of the closure
/// holds the references of the variable where the closure is made only
/// (the analysis does not change them when the variable gets a new value):
/// this check gives the references of the later values. A reference that
/// the value holds is the spec error of `_0`, or the store check.
fn kept_escapes(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    facts: &FnFacts,
    roots: &alpha::Roots,
    unit: &[weft_ir::BodyId],
    (returns, clause_returns): (
        &[crate::analysis::State],
        &std::collections::BTreeMap<weft_ir::BodyId, Vec<crate::analysis::State>>,
    ),
) -> Vec<Diagnostic> {
    use crate::analysis::FnVal;
    use weft_syntax::diag::Code;
    let mut out = Vec::new();
    let Some((&entry, body)) = unit.first().and_then(|b| Some((b, p.body(*b)?))) else {
        return out;
    };
    // The locals of the maker of a closure body stay at the return: a
    // closure in one of them leaves the body too.
    let closure = p.closure_of(entry).is_some();
    let of_maker = |b: weft_ir::BodyId| closure && !unit.contains(&b);
    // The variables of the makers that the closure body captures.
    let captured = |k: crate::analysis::Key| {
        let Some((c, d)) = p.closure_of(entry) else {
            return false;
        };
        (0..d.captures.len()).any(|j| {
            crate::analysis::apply::made_capture_source(p, c, j, k.0)
                .and_then(|q| alpha::owner_local(p, k.0, q.local).ok())
                == Some(k)
        })
    };
    // The clause that a body of the unit is in: its locals have their last
    // values at the return of the clause, not at the return of the unit.
    let clause_of = |b: weft_ir::BodyId| {
        let mut at = b;
        for _ in 0..=p.bodies.len() {
            let x = p.body(at)?;
            match x.kind {
                weft_ir::BodyKind::Clause(..) => return Some(at),
                weft_ir::BodyKind::Handled(_) | weft_ir::BodyKind::Scope(_) => at = x.parent?,
                _ => return None,
            }
        }
        None
    };
    let who = if closure {
        format!("a closure of `{}`", facts.name)
    } else {
        format!("`{}`", facts.name)
    };
    let ret_span = body
        .blocks
        .iter()
        .find(|b| !b.cleanup && matches!(b.term.kind, weft_ir::TermKind::Return))
        .map_or(body.origin.span, |b| b.term.origin.span);
    let mut seen: Vec<(bool, weft_facts::RootId)> = Vec::new();
    let interface = |q: PlaceId| {
        facts.places.get(q.index()).is_some_and(|i| {
            matches!(
                roots.role(i.root),
                Some(
                    alpha::Role::Param(..)
                        | alpha::Role::Held(..)
                        | alpha::Role::Group
                        | alpha::Role::Caller
                        | alpha::Role::Gret(..)
                )
            ) || matches!(roots.role(i.root), Some(alpha::Role::Local(k)) if of_maker(k.0))
        })
    };
    for st in returns {
        // The closures that leave: the result, and the heap slots of the
        // places of the callers, each with the references that it holds.
        let mut leaving: Vec<(Into, crate::analysis::AbsVal)> = Vec::new();
        leaving.push((Into::Result, st.value((entry, body.ret), &[]).flat()));
        for (q, fns) in st.behind_fns() {
            if interface(*q) {
                let mut v = crate::analysis::AbsVal::none();
                v.fns.clone_from(fns);
                v.refs = st.behind().get(q).cloned().unwrap_or_default();
                leaving.push((Into::Place(*q), v));
            }
        }
        for (k, t) in st.trees().filter(|(k, _)| of_maker(k.0)) {
            let v = t.flat();
            if !v.fns.is_empty() && captured(*k) {
                leaving.push((Into::Var(*k), v));
            }
        }
        for (into, v) in leaving {
            // The roots that the value holds already: the spec (or the store
            // check) reports them.
            let held: std::collections::BTreeSet<weft_facts::RootId> = v
                .refs
                .iter()
                .filter_map(|r| facts.places.get(r.index()).map(|i| i.root))
                .collect();
            let mut work: Vec<FnVal> = v.fns.iter().cloned().collect();
            let mut done = std::collections::BTreeSet::new();
            while let Some(f) = work.pop() {
                if !done.insert(f.clone()) {
                    continue;
                }
                // A closure of the component, or a closure that a closure of
                // the component made (class K3-Made of the review of stage
                // F13: `let m = || || print(r.hp); let g = m()`).
                let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
                    continue;
                };
                let Some(decl) = p.closures.get(c.index()) else {
                    continue;
                };
                for (j, cap) in decl.captures.iter().enumerate() {
                    if cap.mode != weft_ir::CaptureMode::Kept {
                        continue;
                    }
                    // The variable of a body of the unit that the capture
                    // shares, through the `Kept` and `ByRef` captures of the makers (a
                    // capture of a capture, `env.j`, has a projection).
                    let found = unit.iter().find_map(|&b| {
                        let src = crate::analysis::apply::made_capture_source(p, c, j, b)?;
                        Some((alpha::owner_local(p, b, src.local).ok()?, src))
                    });
                    let Some((k, src)) = found else {
                        continue;
                    };
                    let path: Vec<crate::analysis::PathStep> = src
                        .proj
                        .iter()
                        .map_while(|pr| match pr {
                            weft_ir::Proj::Field(f) => Some(crate::analysis::PathStep::Field(f.0)),
                            weft_ir::Proj::Variant(v) => {
                                Some(crate::analysis::PathStep::Variant(v.0))
                            }
                            _ => None,
                        })
                        .collect();
                    let src = clause_of(k.0).map_or_else(
                        || st.value(k, &path).flat(),
                        |c| {
                            let mut v = crate::analysis::AbsVal::none();
                            for st in clause_returns.get(&c).into_iter().flatten() {
                                v.join(&st.value(k, &path).flat());
                            }
                            v
                        },
                    );
                    work.extend(src.fns.iter().cloned());
                    for &r in &src.refs {
                        let Some(root) = facts.places.get(r.index()).map(|i| i.root) else {
                            continue;
                        };
                        if held.contains(&root) {
                            continue;
                        }
                        let Some(alpha::Role::Local(key)) = roots.role(root) else {
                            continue;
                        };
                        if of_maker(key.0) {
                            continue;
                        }
                        let stored = !matches!(into, Into::Result);
                        if seen.contains(&(stored, root)) {
                            continue;
                        }
                        seen.push((stored, root));
                        let d = p
                            .bodies
                            .get(key.0.index())
                            .and_then(|b| b.locals.get(key.1.index()));
                        let name = d.map_or_else(String::new, |d| alpha::local_text(tys, d));
                        let what = match d.map(|d| d.kind) {
                            Some(weft_ir::LocalKind::Temp(_)) => "a temporary value".to_string(),
                            Some(weft_ir::LocalKind::Param(_)) => {
                                format!("the by-value parameter `{name}`")
                            }
                            _ => format!("the local `{name}`"),
                        };
                        let shown = facts.place(r).display.clone();
                        let (msg, sp) = match into {
                            Into::Result => (
                                format!(
                                    "the returned closure captures `{shown}`: {what} of {who} goes out of scope at the return",
                                ),
                                ret_span,
                            ),
                            Into::Place(_) | Into::Var(_) => {
                                let role = match into {
                                    Into::Place(q) => {
                                        facts.places.get(q.index()).and_then(|i| roots.role(i.root))
                                    }
                                    Into::Var(k) => Some(alpha::Role::Local(k)),
                                    Into::Result => None,
                                };
                                let place = match role {
                                    Some(alpha::Role::Local(k)) => {
                                        let d = p.body(k.0).and_then(|b| b.locals.get(k.1.index()));
                                        let name = d
                                            .map_or_else(String::new, |d| alpha::local_text(tys, d));
                                        format!("into the captured variable `{name}`")
                                    }
                                    Some(alpha::Role::Param(b, i) | alpha::Role::Held(b, i)) => {
                                        format!(
                                            "behind the parameter `{}`",
                                            crate::analysis::transfer::param_name(p, b, i)
                                        )
                                    }
                                    _ => "into a place of a caller".to_string(),
                                };
                                let lit = p.body(decl.body).map_or(ret_span, |b| b.origin.span);
                                (
                                    format!(
                                        "{who} puts a closure that captures `{shown}` {place}: {what} goes out of scope at the return",
                                    ),
                                    lit,
                                )
                            }
                        };
                        let span = weft_syntax::ast::Span {
                            lo: sp.lo,
                            hi: sp.hi,
                        };
                        let mut diag = Diagnostic::error(Code::W0204, msg, span);
                        diag.unit = body.origin.span.unit as usize;
                        out.push(diag);
                    }
                }
            }
        }
    }
    out
}

/// The templates of each block of `body` that the entry reaches, with the
/// states of the analysis: each statement, then the terminator. A cleanup
/// block has one copy for each abort destination that reaches it
/// (`frames`, `docs/ir.md` 6.5).
///
/// The blocks go in reverse post-order. The analysis keeps the state of
/// each join block only (`crate::analysis::States`): the state at the
/// entry of another block is the state on the edge from its one
/// predecessor, which this function computes and keeps until it uses it.
fn emit_blocks(
    em: &mut templates::Em<'_>,
    table: &nodes::NodeTable,
    frames: &frames::Frames,
    states: &crate::analysis::States,
    body: &weft_ir::Body,
) -> Result<(), alpha::AlphaError> {
    use nodes::NORMAL;
    let bid = em.body;
    let mut pending: std::collections::HashMap<weft_ir::BlockId, crate::analysis::State> =
        std::collections::HashMap::new();
    for block in weft_ir::order::reverse_post_order(body) {
        let Some(blk) = body.blocks.get(block.index()) else {
            continue;
        };
        let start = match states.at(block) {
            Some(s) => s.clone(),
            None => match pending.remove(&block) {
                Some(s) => s,
                None => continue,
            },
        };
        frame::note_reached(bid, block);
        // A cleanup block: each copy that the node table made.
        let copies = if blk.cleanup {
            table.copies(bid, block)
        } else {
            vec![NORMAL]
        };
        let mut after = None;
        for dest in copies {
            let st = emit_block(em, table, frames, &start, body, block, dest)?;
            after.get_or_insert(st);
        }
        // The states on the edges to the blocks that are not join blocks.
        let after = match after {
            Some(st) => st,
            None => after_stmts(em, &start, blk)?,
        };
        let needs = blk
            .term
            .kind
            .unwind()
            .into_iter()
            .chain(blk.term.kind.normal_successors())
            .any(|to| !states.is_join(to));
        if needs {
            let mut cx = em_cx(em);
            for (to, st) in crate::analysis::edges(&mut cx, bid, block, &blk.term.kind, after)? {
                if !states.is_join(to) {
                    pending.insert(to, st);
                }
            }
        }
    }
    em.cleanup = false;
    em.skip_s = None;
    em.taken.clear();
    templates::kept_runs(em);
    Ok(())
}

/// The state after the statements of block `blk`, from the state `start`
/// at its entry, with no templates.
fn after_stmts(
    em: &mut templates::Em<'_>,
    start: &crate::analysis::State,
    blk: &weft_ir::Block,
) -> Result<crate::analysis::State, alpha::AlphaError> {
    let bid = em.body;
    let mut st = start.clone();
    let mut cx = em_cx(em);
    for s in &blk.stmts {
        crate::analysis::transfer::stmt(&mut cx, bid, &mut st, &s.kind)?;
    }
    Ok(st)
}

/// The templates of copy `dest` of block `block` of `body`, from the state
/// `start` of the analysis at its entry. Returns the state after the
/// statements of the block (before its terminator).
fn emit_block(
    em: &mut templates::Em<'_>,
    table: &nodes::NodeTable,
    frames: &frames::Frames,
    start: &crate::analysis::State,
    body: &weft_ir::Body,
    block: weft_ir::BlockId,
    dest: u32,
) -> Result<crate::analysis::State, alpha::AlphaError> {
    use crate::analysis::transfer;
    use nodes::{NodeKey, Phase, NORMAL, TERM};
    let bid = em.body;
    let Some(blk) = body.blocks.get(block.index()) else {
        return Ok(start.clone());
    };
    em.cleanup = blk.cleanup;
    let mut st = start.clone();
    // The parts that the binds of the current pattern moved, by local.
    let mut run: Vec<(crate::analysis::Key, Vec<crate::analysis::PathStep>)> = Vec::new();
    for (si, s) in blk.stmts.iter().enumerate() {
        em.skip_s = None;
        em.taken.clear();
        match pattern_bind(em.p, bid, body, s)? {
            Bind::Part(k, path, moves) => {
                // A copy of a part that can be a `once` closure moves it
                // (stage F12, `docs/ir.md` 5.22).
                let moves = moves || copy_once(em, &st, s)?;
                // A later bind of another part of the same local is one move
                // with the earlier binds. A bind of a part that overlaps a
                // moved part reads a moved value: it keeps its use of `S(l)`
                // (W0302; review of stage F8, `consume_r(s.items, &s.items)`).
                let overlaps =
                    |p: &[crate::analysis::PathStep]| p.starts_with(&path) || path.starts_with(p);
                if run.iter().any(|(rk, _)| *rk == k)
                    && !run.iter().any(|(rk, rp)| *rk == k && overlaps(rp))
                {
                    em.skip_s = Some(k);
                }
                em.taken.clone_from(&run);
                if moves {
                    run.push((k, path));
                }
            }
            Bind::Consumed(k, path) => run.push((k, path)),
            Bind::Keep => {}
            Bind::Other => run.clear(),
        }
        if let weft_ir::StmtKind::Assign(_, rv) = &s.kind {
            take_parts(em, bid, &transfer::rvalue_operands(rv));
        }
        let at = u32::try_from(si).unwrap_or(u32::MAX);
        let key = NodeKey {
            body: bid,
            block,
            at,
            phase: Phase::Main,
            dest,
        };
        let pair = match &s.kind {
            weft_ir::StmtKind::Drop(_) => em.vars.get(&vars::VarKey::D(bid, block, at)),
            weft_ir::StmtKind::Assign(..) if si > 0 => {
                let prev = at - 1;
                match blk.stmts.get(si - 1).map(|x| &x.kind) {
                    Some(weft_ir::StmtKind::Drop(_)) => {
                        em.vars.get(&vars::VarKey::D(bid, block, prev))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        // A closure sees the values of the body when it runs: the state
        // before its literal (`docs/ir.md` 6.5).
        if let (
            Some(u),
            weft_ir::StmtKind::Assign(
                _,
                weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(_), _),
            ),
        ) = (em.union.as_mut(), &s.kind)
        {
            u.join(&st);
        }
        if let (Some(u), weft_ir::StmtKind::Dead(_)) = (em.last.as_mut(), &s.kind) {
            u.join(&st);
        }
        if let Some(n) = table.get(key) {
            em.at = (block, at);
            em.holders.before(n, &st, em.facts);
            let mark = em.facts.mutates_at.len();
            templates::stmt(em, n, &st, &s.kind, pair)?;
            // The change of the destination of an assignment that moves a
            // `Box` with a place field is at the node before (follow-up
            // F8.1): the new value binds after it.
            let over = NodeKey {
                phase: Phase::Overwrite,
                ..key
            };
            if let Some(o) = table.get(over) {
                for m in em.facts.mutates_at.iter_mut().skip(mark) {
                    if m.0 == n {
                        m.0 = o;
                    }
                }
            }
        }
        let mut cx = em_cx(em);
        transfer::stmt(&mut cx, bid, &mut st, &s.kind)?;
    }
    // The binds of a pattern end at the terminator.
    em.skip_s = None;
    em.taken.clear();
    take_parts(em, bid, &term_operands(&blk.term.kind));
    let at = |phase, dest| NodeKey {
        body: bid,
        block,
        at: TERM,
        phase,
        dest,
    };
    // No code runs after the end of a body that the runtime starts: no
    // closure of an inner body sees the last values of its variables there
    // (hole hunt round 67).
    let over = em.runtime_starts
        && bid == em.body
        && matches!(
            blk.term.kind,
            weft_ir::TermKind::Return | weft_ir::TermKind::UnwindExit
        );
    if let Some(u) = em.union.as_mut() {
        if over {
            let mut end = st.clone();
            for l in 0..body.locals.len() {
                let k = (bid, weft_ir::LocalId(u32::try_from(l).unwrap_or(u32::MAX)));
                if transfer::keeper(em.p, k) == Some(transfer::Keeper::Inner) {
                    end.clear(k, &[]);
                }
            }
            u.join(&end);
        } else {
            u.join(&st);
        }
    }
    if let Some(slot) = em.sites.as_mut().and_then(|m| m.get_mut(&(bid, block))) {
        match slot {
            Some(u) => {
                u.join(&st);
            }
            None => *slot = Some(st.clone()),
        }
    }
    let Some(n) = table.get(at(Phase::Main, dest)) else {
        return Ok(st);
    };
    // The state at a `Return` of the function, the closure or the clause of
    // these facts (a handled body gives its value to the `handle`, a scope
    // body to the `scope`).
    let own_return = bid == em.body
        || em.p.body(bid).is_some_and(|b| {
            !matches!(
                b.kind,
                weft_ir::BodyKind::Handled(_)
                    | weft_ir::BodyKind::Clause(..)
                    | weft_ir::BodyKind::Scope(_)
            )
        });
    if matches!(blk.term.kind, weft_ir::TermKind::Return) && dest == NORMAL && own_return {
        em.returns.push(st.clone());
    }
    // The abort destinations of the terminator, and their `FrameEnd`
    // nodes (`docs/ir.md` 6.5).
    let dests = frames.dests(bid, block);
    let aborts: Vec<weft_facts::NodeId> = dests
        .iter()
        .filter_map(|d| table.get(at(Phase::FrameEnd, d.id())))
        .collect();
    // Each node of the terminator sees the state before it.
    // The `AbortValue` node of each destination whose clause gives a value.
    let values: Vec<(u32, weft_facts::NodeId)> = dests
        .iter()
        .filter(|d| d.value())
        .filter_map(|d| {
            table
                .get(at(Phase::AbortValue, d.id()))
                .map(|n| (d.id(), n))
        })
        .collect();
    handlers::unbound_at_aborts(em, block, &values);
    // A node that a `multi` resume runs again (plan stage F16): its `Copy`
    // node, and its `Ret` and `FrameEnd` see the state of the re-run too.
    let copy = (dest == NORMAL)
        .then(|| table.get(at(Phase::Copy, NORMAL)))
        .flatten();
    let rerun = copy.and_then(|_| em.hx.reentry.get(&(bid, block)).map(|(s, _)| s.clone()));
    let joined = rerun.as_ref().map(|r| {
        let mut j = st.clone();
        j.join(r);
        j
    });
    for (ph, m) in [Phase::Main, Phase::Ret, Phase::FrameEnd]
        .iter()
        .filter_map(|&ph| table.get(at(ph, dest)).map(|m| (ph, m)))
    {
        // The `FrameEnd` of a `scope` runs after its body: `scope` records
        // the state after the body there. (The first record of a node stays.)
        if ph == Phase::FrameEnd && matches!(blk.term.kind, weft_ir::TermKind::Scope { .. }) {
            continue;
        }
        let s = match (&joined, ph) {
            (Some(j), Phase::Ret | Phase::FrameEnd) => j,
            _ => &st,
        };
        em.holders.before(m, s, em.facts);
    }
    for m in aborts.iter().copied().chain(values.iter().map(|(_, n)| *n)) {
        em.holders.before(m, &st, em.facts);
    }
    if let (Some(c), Some(r)) = (copy, &rerun) {
        em.holders.before(c, r, em.facts);
    }
    em.at = (block, TERM);
    match &blk.term.kind {
        weft_ir::TermKind::Call { .. } => {
            // The task nodes of a callee that runs a value as a task (plan
            // stage F19).
            let runs = frames.run_task_nodes(bid, block);
            em.task_nodes = (1..=runs)
                .filter_map(|i| table.get(at(Phase::Task(i), NORMAL)))
                .collect();
            // The task nodes of the late slots of the call, after all the
            // other task nodes (plan stage R0z Z9c-B, S1).
            let before = frames.task_nodes(bid, block);
            let late = em.hx.late_slots.get(&(bid, block)).map_or(0, Vec::len);
            let late = u32::try_from(late.saturating_mul(frames::TASK_NODES)).unwrap_or(0);
            em.late_nodes = (1..=late)
                .filter_map(|i| table.get(at(Phase::Task(before.saturating_add(i)), NORMAL)))
                .collect();
            // The task nodes of each local handler whose clause can run
            // while a task of the call runs (follow-up F19.5).
            em.wait_nodes = Vec::new();
            for (j, &h) in frames.wait_handlers(bid, block).iter().enumerate() {
                let k = u32::try_from(j.saturating_mul(frames::WAIT_NODES)).unwrap_or(u32::MAX);
                let node = |i: u32| {
                    table.get(at(
                        Phase::Task(runs.saturating_add(k).saturating_add(i)),
                        NORMAL,
                    ))
                };
                if let (Some(a), Some(b), Some(c), Some(d)) = (node(1), node(2), node(3), node(4)) {
                    em.wait_nodes.push((h, [a, b, c, d]));
                }
            }
            // Code of a local handler that can run at the node (follow-up
            // F19.4, R2-1). With task nodes for the clauses (follow-up
            // F19.5), a task of a late run does not start before the node
            // for a clause or for the destination of an abort: the task of
            // the clause runs at its own node (`templates::wait_tasks`), and
            // the task starts on the abort path at the `FrameEnd` of each
            // abort to a local handler (`Em::abort_starts`).
            let to_local = dests
                .iter()
                .any(|d| matches!(d, frames::Dest::Handler { .. }));
            let clauses =
                !frames::clause_handlers(em.p, em.tys, em.sums, bid, &blk.term.kind).is_empty();
            let rerun =
                frames::row_multi(em.p, em.tys, em.sums, bid, &blk.term.kind) || copy.is_some();
            let waited = !em.wait_nodes.is_empty();
            let local_code = rerun || (!waited && (to_local || clauses));
            em.abort_starts = if waited {
                dests
                    .iter()
                    .filter(|d| matches!(d, frames::Dest::Handler { .. }))
                    .filter_map(|d| table.get(at(Phase::FrameEnd, d.id())))
                    .collect()
            } else {
                Vec::new()
            };
            let nodes = templates::CallNodes {
                main: n,
                ret: table.get(at(Phase::Ret, NORMAL)),
                frame_end: table.get(at(Phase::FrameEnd, NORMAL)),
                aborts,
                may_abort: !dests.is_empty(),
                values,
                local_code,
            };
            // The callee can run a function value after a clause of a local
            // handler: the values are the ones that it can see then.
            let before = st.clone();
            let st = if em.p.resume_run_at(bid, block).is_some() {
                before.clone()
            } else {
                transfer::state_in_call(&mut em.cx(), (bid, block), &before, &blk.term.kind)?
            };
            let rows = templates::CallRows::new(em);
            templates::call(em, &nodes, &st, block, &blk.term.kind, blk.term.origin.span)?;
            templates::closures_behind(em, (&nodes, &rows), &before, &blk.term.kind)?;
            // A runtime resume node (plan stage R0z Z4b): the resume point
            // of the clause.
            handlers::runtime_resume(em, &nodes, block);
            handlers::call_clauses(em, &nodes, &st, &blk.term.kind)?;
            templates::given_back_runs(em, &nodes, &st, block, blk.term.origin.span)?;
            templates::call_joins(em, &nodes, &st, &blk.term.kind)?;
            templates::wait_tasks(em, n, blk.term.origin.span);
            em.wait_nodes.clear();
            em.late_nodes.clear();
            em.abort_starts.clear();
        }
        weft_ir::TermKind::Perform { cap, .. } => {
            // The task nodes of the code of a clause of a handler of a caller
            // that runs a function value of an argument as a task (stage R0h).
            let runs = frames.run_task_nodes(bid, block);
            em.task_nodes = (1..=runs)
                .filter_map(|i| table.get(at(Phase::Task(i), NORMAL)))
                .collect();
            let nodes = templates::CallNodes {
                main: n,
                ret: table.get(at(Phase::Ret, NORMAL)),
                frame_end: None,
                aborts: Vec::new(),
                may_abort: !dests.is_empty(),
                values,
                local_code: true,
            };
            match cap {
                weft_ir::CapOperand::Local(c)
                    if crate::analysis::clause::captured_cap(em.p, em.tys, bid, c).is_some() =>
                {
                    templates::perform(em, &nodes, &st, &blk.term.kind)?;
                }
                // A handler with no clause for the operation passes it on to
                // a caller (stage R0d): a perform through the row.
                weft_ir::CapOperand::Local(c)
                    if matches!(&blk.term.kind, weft_ir::TermKind::Perform { op, .. }
                        if crate::analysis::clause::passes_to_caller(em.p, bid, c, *op).is_some()
                            || crate::analysis::clause::passes_to_capture(em.p, bid, c, *op).is_some()) =>
                {
                    templates::perform(em, &nodes, &st, &blk.term.kind)?;
                }
                weft_ir::CapOperand::Local(_) => {
                    handlers::perform_local(em, &nodes, &st, block, &blk.term.kind)?;
                }
                weft_ir::CapOperand::Row(_) => {
                    templates::perform(em, &nodes, &st, &blk.term.kind)?;
                }
            }
            // W0705 (ADR 0014): the declared parameter types of the operation.
            flows::perform(em, n, &st, &blk.term.kind)?;
        }
        weft_ir::TermKind::Resume { .. } => {
            let nodes = templates::CallNodes {
                main: n,
                ret: table.get(at(Phase::Ret, NORMAL)),
                frame_end: table.get(at(Phase::FrameEnd, NORMAL)),
                aborts,
                may_abort: !dests.is_empty(),
                values,
                local_code: true,
            };
            handlers::resume(em, &nodes, &st, &blk.term.kind)?;
        }
        weft_ir::TermKind::Handle { handler, dest, .. } => {
            emit_handle(em, table, frames, &st, block, n, (*handler, dest))?;
        }
        weft_ir::TermKind::Scope { scope, dest, .. } => {
            emit_scope(em, table, frames, &st, block, n, (*scope, dest))?;
        }
        weft_ir::TermKind::Spawn {
            site,
            scope,
            task,
            dest,
            ..
        } => {
            let after = match blk.term.kind {
                weft_ir::TermKind::Spawn { next, .. } => table.first(bid, next, NORMAL),
                _ => None,
            };
            // The second node of the run of a task that runs a value more
            // than once (plan stage R0z Z9a).
            let again = table.get(at(Phase::Task(1), NORMAL));
            if let Some(a) = again {
                em.holders.before(a, &st, em.facts);
            }
            templates::spawn(
                em,
                (n, again, after),
                &st,
                block,
                (*site, scope, task, dest.as_ref()),
                blk.term.origin.span,
            )?;
        }
        weft_ir::TermKind::Fork {
            sites,
            branches,
            dest: d,
            ..
        } => {
            let nodes = templates::CallNodes {
                main: n,
                ret: table.get(at(Phase::Ret, NORMAL)),
                frame_end: None,
                aborts,
                may_abort: !dests.is_empty(),
                values,
                local_code: true,
            };
            // Branch `i` starts at `Task(i + 1)`; the branches end at
            // `Task(k + 1)` (plan stage F19).
            let k = u32::try_from(branches.len()).unwrap_or(u32::MAX);
            let starts: Vec<weft_facts::NodeId> = (1..=k)
                .filter_map(|i| table.get(at(Phase::Task(i), NORMAL)))
                .collect();
            let end = table.get(at(Phase::Task(k.saturating_add(1)), NORMAL));
            templates::fork(
                em,
                (&nodes, &starts, end),
                &st,
                block,
                (sites, branches, d),
                blk.term.origin.span,
            )?;
            handlers::call_clauses(em, &nodes, &st, &blk.term.kind)?;
        }
        weft_ir::TermKind::Join { task, dest, .. } => {
            let nodes = templates::CallNodes {
                main: n,
                ret: table.get(at(Phase::Ret, NORMAL)),
                frame_end: None,
                aborts: Vec::new(),
                may_abort: !dests.is_empty(),
                values,
                local_code: true,
            };
            templates::join(em, &nodes, &st, task, dest)?;
            handlers::call_clauses(em, &nodes, &st, &blk.term.kind)?;
        }
        weft_ir::TermKind::ScopeWait {
            scope,
            orphans,
            next,
            ..
        } => {
            let nodes = templates::CallNodes {
                main: n,
                ret: table.first(bid, *next, NORMAL),
                frame_end: None,
                aborts: Vec::new(),
                may_abort: !dests.is_empty(),
                values,
                local_code: true,
            };
            templates::scope_wait(em, &nodes, &st, scope, orphans)?;
            handlers::call_clauses(em, &nodes, &st, &blk.term.kind)?;
        }
        weft_ir::TermKind::Detach { task, next } => {
            let after = table.first(bid, *next, NORMAL);
            templates::detach(em, n, &st, block, task, after)?;
        }
        weft_ir::TermKind::Goto(_) if em.p.copied_call_at(bid, block).is_some() => {
            templates::copied_call(em, n, &st, block)?;
        }
        _ => templates::term(em, n, &st, &blk.term.kind, blk.term.origin.span)?,
    }
    // The part `row_refs` of the summary (plan stage R0z Z2, fix 1): the
    // groups that the frames hold a reference into at a node that waits at
    // a `multi` operation of a handler of a caller.
    if frames::row_multi(em.p, em.tys, em.sums, bid, &blk.term.kind)
        || em.hx.dyn_rows.contains(&(bid, block))
    {
        handlers::note_row_refs(em, &st, &blk.term.kind, (bid, block));
    }
    if let (Some(c), Some(_)) = (copy, &rerun) {
        // The copied frames: up to the local handler, or up to the `Return`
        // of the function for a handler of a caller.
        let row = frames::row_multi(em.p, em.tys, em.sums, bid, &blk.term.kind)
            || em.hx.dyn_rows.contains(&(bid, block));
        // A node that can run a clause of a local handler and wait at an
        // operation of a caller (a function value, plan stage F17.2) takes
        // the smaller set of copied frames: the frames up to the local
        // handler. A local outside them keeps its state at the copy.
        let local = frames.reentry_root(em.p, bid, block);
        // A node of a clause (stage R0k-c2): the copied frames are the
        // frames of the chain of clauses up to the function.
        let chain = match local {
            None if row => handlers::clause_chain(em.p, bid),
            // A node in a clause inside the handled body of the local
            // handler (C8): the clause frames on the way.
            Some(hb) => handlers::local_chain(em.p, bid, hb).filter(|c| !c.is_empty()),
            None => None,
        };
        let root = match local {
            Some(r) => r,
            None if row => chain
                .as_ref()
                .and_then(|c| c.last().copied())
                .unwrap_or_else(|| handlers::splice_root(em.p, bid)),
            None => bid,
        };
        let row_returns: Vec<weft_facts::NodeId> = if row && local.is_some() {
            let top = handlers::splice_root(em.p, bid);
            em.p.body(top)
                .map(|b| {
                    b.blocks
                        .iter()
                        .enumerate()
                        .filter(|(_, x)| {
                            !x.cleanup && matches!(x.term.kind, weft_ir::TermKind::Return)
                        })
                        .filter_map(|(i, _)| {
                            table.get(NodeKey {
                                body: top,
                                block: weft_ir::BlockId(u32::try_from(i).unwrap_or(u32::MAX)),
                                at: nodes::TERM,
                                phase: nodes::Phase::Main,
                                dest: NORMAL,
                            })
                        })
                        .collect()
                })
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        // A re-entry through a handler of a caller at a call of a known
        // function, or of a closure, that can resume more than once (class
        // D-ROW-MID of the third review of group D) gets the copy of the
        // frame too. An unknown function value does not (corpus 102,
        // `bump`): the caller of this function gives it. A closure of this
        // function that a callee runs does (`Handlers::real_rows`, hole hunt
        // round 25).
        // A row of a clause that only the analysis finds (plan stage R0z
        // Z7, `frames::ClauseDynRows`) gets it too: the value comes from the
        // nodes that run the clause, and the frame of the value holds the
        // references of its environment across the operation.
        let known = local.is_none()
            && (frames::row_multi(em.p, em.tys, em.sums, bid, &blk.term.kind)
                || frames::clause_dyn_row(bid, block)
                || em.hx.real_rows.contains(&(bid, block))
                || (em.hx.dyn_rows.contains(&(bid, block))
                    && frames::runs_closure(em.p, bid, &blk.term.kind)));
        handlers::copy_node(
            em,
            (c, n),
            (block, root, local.is_some() || known),
            (&row_returns, chain.as_deref()),
            &st,
            &blk.term.kind,
        );
    }
    Ok(st)
}

/// The templates of the `handle` of handler `h` at the end of block
/// `block`, whose `Main` node is `n`, from the state `st` before it (plan
/// stage F14, `docs/ir.md` 6.4 and 6.5): `Main`; the handled body, with the
/// states of its analysis from the state before the `handle`; then `Exit`
/// in the state at the end of the handled body, and `Post` in the state
/// after the code of the clauses.
fn emit_handle(
    em: &mut templates::Em<'_>,
    table: &nodes::NodeTable,
    frames: &frames::Frames,
    st: &crate::analysis::State,
    block: weft_ir::BlockId,
    n: weft_facts::NodeId,
    (h, dest): (weft_ir::HandlerId, &weft_ir::Place),
) -> Result<(), alpha::AlphaError> {
    use nodes::{NodeKey, Phase, NORMAL, TERM};
    let site = em.body;
    let p = em.p;
    handlers::handle_main(em, n, h)?;
    let out = crate::analysis::clause::handle_run(&mut em_cx(em), site, st, h)?;
    let hb = p
        .handlers
        .get(h.index())
        .map(|d| d.handled)
        .ok_or_else(|| alpha::AlphaError::BadPlace(format!("no handler h{}", h.0)))?;
    let hbody = p
        .body(hb)
        .ok_or_else(|| alpha::AlphaError::BadPlace(format!("no body b{}", hb.0)))?;
    // The re-entries of a `multi` handler (plan stage F16): the `Copy` node
    // of each node that runs its clause sees the state of the re-run.
    for (b, blk, s, v) in &out.reentries {
        match em.hx.reentry.get_mut(&(*b, *blk)) {
            Some((have, hv)) => {
                have.join(s);
                hv.join(v);
            }
            None => {
                em.hx.reentry.insert((*b, *blk), (s.clone(), v.clone()));
            }
        }
    }
    let saved = (em.ret_places.take(), em.cleanup, em.skip_s);
    em.body = hb;
    let r = emit_blocks(em, table, frames, &out.states, hbody);
    em.body = site;
    em.ret_places = saved.0;
    em.cleanup = saved.1;
    em.skip_s = saved.2;
    r?;
    let at = |phase| NodeKey {
        body: site,
        block,
        at: TERM,
        phase,
        dest: NORMAL,
    };
    let exit = table.get(at(Phase::Exit));
    // The variables that `Exit` binds (`rebound_at`): `PostValue` binds them
    // again (issue #198).
    let bound: Vec<weft_facts::VarId> = if let (Some(x), Some(ex)) = (exit, &out.exit) {
        em.holders.before(x, ex, em.facts);
        let from = em.facts.rebound_at.len();
        handlers::handle_exit(em, x, ex, h, dest, &out.value)?;
        em.facts
            .rebound_at
            .get(from..)
            .unwrap_or_default()
            .iter()
            .filter(|&&(_, n)| n == x)
            .map(|&(v, _)| v)
            .collect()
    } else {
        Vec::new()
    };
    if let Some(post) = table.get(at(Phase::Post)) {
        em.holders.before(post, &out.after, em.facts);
        // A clause that can run more than once runs its code after
        // `resume` once for each run: `Post` is in a cycle through the
        // `Copy` node of the `handle` (plan stages F15, F16).
        if let Some(c) = table.get(at(Phase::Copy)) {
            em.holders.before(c, &out.after, em.facts);
        }
        // A later `resume` of a `multi` clause runs the rest of the handled
        // body again at `Post`: its aborts unwind the handled bodies up to
        // their local handlers (plan stage F16).
        let spares = crate::analysis::clause::multi_twice(p, h)
            .then(|| frames.rerun_spares(p, h))
            .flatten();
        handlers::handle_post(em, exit, &[post], (h, spares));
        // The handled body can return with no run of a clause: `Post` has a
        // path that runs no code of a clause (`project`).
        // The clauses that wait when a clause ends the `handle` can be some of
        // the clauses only.
        if out.waiting > 0 {
            table.pending_edge(em.facts, (site, block));
        }
        if frames.post_maybe(h) || out.waiting > 1 {
            em.hx.maybe_runs.insert((post, h));
        }
        // A clause that resumes gives the value of the `handle` after its
        // code after `resume` ran (issue #198, `docs/ir.md` 6.4): the value
        // binds again after `Post`, so a change at `Post` does not reach it.
        // The facts of the clause check its value at its end (the variable
        // `clause value`, and `x` of `let x = resume(..)`). Without a clause
        // run, `Post` changes nothing. A linear variable keeps one binding.
        if let Some(pv) = table.get(at(Phase::PostValue)) {
            em.holders.before(pv, &out.after, em.facts);
            handlers::handle_post_value(em, pv, &bound);
            // The handled body does not end, but a clause ends the `handle`
            // while other clauses wait: they give the value here.
            if out.exit.is_none() && out.waiting > 0 {
                handlers::landed_value(em, pv, &out.after, dest, &out.value)?;
            }
        }
        // A clause that can wait at a `multi` operation of a caller after its
        // `resume` (stage R0k-c2): a later `resume` runs its rest again, then
        // the code after the `handle`, from a copy of the frames.
        let row_copy = table.get(NodeKey {
            body: site,
            block,
            at: TERM,
            phase: Phase::Copy,
            dest: nodes::ROW,
        });
        if let Some(c) = row_copy {
            let mut sr = out.after.clone();
            let clauses: Vec<weft_ir::BodyId> = p
                .handlers
                .get(h.index())
                .map(|d| d.clauses.iter().map(|(_, c)| *c).collect())
                .unwrap_or_default();
            for ((b, _), (s, _)) in &em.hx.reentry {
                if clauses
                    .iter()
                    .any(|&c| crate::analysis::clause::inside(p, *b, c))
                {
                    sr.join(s);
                }
            }
            em.holders.before(c, &sr, em.facts);
            let chain = handlers::clause_chain(p, site);
            let root = chain
                .as_ref()
                .and_then(|c| c.last().copied())
                .unwrap_or_else(|| handlers::splice_root(p, site));
            let term = p
                .body(site)
                .and_then(|b| b.blocks.get(block.index()))
                .map(|b| b.term.kind.clone());
            if let Some(term) = term {
                handlers::copy_node(
                    em,
                    (c, post),
                    (block, root, false),
                    (&[], chain.as_deref()),
                    &sr,
                    &term,
                );
            }
        }
    }
    if let Some(landing) = table.get(at(Phase::Landing)) {
        em.holders.before(
            landing,
            out.landing.as_ref().unwrap_or(&out.after),
            em.facts,
        );
        em.hx.landings.push((h, landing));
    }
    Ok(())
}

/// The nodes of each `handle` that run after its handled body: the code
/// after a handler that caught an abort goes through one of them. (So does
/// the code after a handled body that returned.)
fn landings(
    p: &weft_ir::Program,
    table: &nodes::NodeTable,
) -> std::collections::BTreeSet<weft_facts::NodeId> {
    table
        .iter()
        .filter(|(k, _)| {
            k.at == nodes::TERM
                && k.phase != nodes::Phase::Main
                && p.body(k.body)
                    .and_then(|b| b.blocks.get(k.block.index()))
                    .is_some_and(|b| matches!(b.term.kind, weft_ir::TermKind::Handle { .. }))
        })
        .map(|(_, &n)| n)
        .collect()
}

/// Adds the abort nodes of the calls of the runs `at`
/// ([`nodes::NodeTable::abort_twins`]).
fn with_aborts(
    table: &nodes::NodeTable,
    mut at: Vec<(u32, bool, weft_facts::NodeId)>,
) -> Vec<(u32, bool, weft_facts::NodeId)> {
    let twins = table.abort_twins(&at.iter().map(|x| x.2).collect());
    let more: Vec<_> = at
        .iter()
        .flat_map(|&(i, cap, n)| {
            let twins = twins.iter().filter(move |t| t.0 == n);
            twins.map(move |t| (i, cap, t.1))
        })
        .collect();
    at.extend(more);
    at
}

/// Adds the abort nodes of the calls of the runs `runs` to their nodes
/// (`RunOf::nodes`, [`nodes::NodeTable::abort_twins`]). Returns the nodes from
/// before: [`unsure_runs`] asks for the paths with no run, and an abort can
/// come before the run.
fn add_aborts(
    table: &nodes::NodeTable,
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
) -> Vec<Vec<weft_facts::NodeId>> {
    let at = runs.iter().flat_map(|(r, _)| r.nodes.iter().copied());
    let twins = table.abort_twins(&at.collect());
    let mut old = Vec::new();
    for (r, _) in runs.iter_mut() {
        old.push(r.nodes.clone());
        let more = twins.iter().filter(|t| r.nodes.contains(&t.0));
        let more: Vec<weft_facts::NodeId> = more.map(|t| t.1).collect();
        r.nodes.extend(more);
        r.nodes.sort();
        r.nodes.dedup();
    }
    old
}

/// Sets the nodes of the runs `runs` to `nodes`.
fn set_nodes(
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
    nodes: Vec<Vec<weft_facts::NodeId>>,
) {
    for ((r, _), ns) in runs.iter_mut().zip(nodes) {
        r.nodes = ns;
    }
}

/// The nodes that copy the frames for a later `resume`.
fn copies(table: &nodes::NodeTable) -> std::collections::BTreeSet<weft_facts::NodeId> {
    table
        .iter()
        .filter(|(k, _)| k.phase == nodes::Phase::Copy)
        .map(|(_, &n)| n)
        .collect()
}

/// Finds the runs `runs` of a body that some paths of the facts `facts` do
/// not reach (hole hunt round 18). A path starts at the node `entry`.
///
/// - A path to a node of `returns` with no run node of the value: the value
///   can stay with no run (`RunOf::maybe`). The blocks of the entry body do
///   not show this for a run in a `handle` or a `scope`.
/// - A path to a node of `aborts` (the end of the body on an abort) with no
///   run node of the value: the body can abort while it holds the value
///   (`RunOf::late`).
///
/// A run node ends the path, also its abort: the callee has the value then,
/// and its summary says if it can abort first. If it can, and the node is one
/// of `caught`, the body can lose the value and not abort (`RunOf::caught`).
fn unsure_runs(
    facts: &FnFacts,
    entry: weft_facts::NodeId,
    returns: &[weft_facts::NodeId],
    aborts: &[weft_facts::NodeId],
    caught: &std::collections::BTreeSet<weft_facts::NodeId>,
    runs: &mut [(crate::analysis::transfer::RunOf, bool)],
) {
    use std::collections::{BTreeSet, HashMap};
    if runs.is_empty() {
        return;
    }
    let mut succ: HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    for (r, _) in runs.iter_mut() {
        r.caught |= r.late && r.nodes.iter().any(|n| caught.contains(n));
    }
    let keys: BTreeSet<crate::analysis::summary::RunKey> = runs
        .iter()
        .map(|(r, _)| (r.param, r.capture, r.result))
        .collect();
    for key in keys {
        let of = |r: &crate::analysis::transfer::RunOf| (r.param, r.capture, r.result) == key;
        let at: BTreeSet<weft_facts::NodeId> = runs
            .iter()
            .filter(|(r, _)| of(r) && !r.maybe)
            .flat_map(|(r, _)| r.nodes.iter().copied())
            .collect();
        let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
        let mut work = vec![entry];
        while let Some(n) = work.pop() {
            if !at.contains(&n) && seen.insert(n) {
                work.extend(succ.get(&n).into_iter().flatten().copied());
            }
        }
        let maybe = returns.iter().any(|n| seen.contains(n));
        let late = aborts.iter().any(|n| seen.contains(n));
        for (r, _) in runs.iter_mut().filter(|(r, _)| of(r)) {
            r.maybe |= maybe;
            r.late |= late;
        }
    }
}

/// The nodes of the terminators whose abort a handler of the component
/// catches (hole hunt round 18): the unwinding from the node reaches the
/// `Landing` node of a `handle`. The search goes back from the landings over
/// the nodes of the unwinding: the cleanup blocks, and the nodes of a
/// terminator for an abort destination.
fn caught_nodes(
    p: &weft_ir::Program,
    table: &nodes::NodeTable,
    facts: &FnFacts,
) -> std::collections::BTreeSet<weft_facts::NodeId> {
    use std::collections::{BTreeSet, HashMap};
    let keys: HashMap<weft_facts::NodeId, nodes::NodeKey> =
        table.iter().map(|(k, &n)| (n, *k)).collect();
    let mut pred: HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        pred.entry(b).or_default().push(a);
    }
    let unwinds = |k: &nodes::NodeKey| {
        k.dest != nodes::NORMAL
            || p.body(k.body)
                .and_then(|b| b.blocks.get(k.block.index()))
                .is_some_and(|b| b.cleanup)
    };
    let mut work: Vec<weft_facts::NodeId> = keys
        .iter()
        .filter(|(_, k)| k.phase == nodes::Phase::Landing)
        .flat_map(|(n, _)| pred.get(n).into_iter().flatten().copied())
        .collect();
    let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
    let mut from = BTreeSet::new();
    while let Some(n) = work.pop() {
        if !seen.insert(n) {
            continue;
        }
        match keys.get(&n) {
            Some(k) if !unwinds(k) => {
                from.insert((k.body, k.block, k.at));
            }
            _ => work.extend(pred.get(&n).into_iter().flatten().copied()),
        }
    }
    // The other phases of the terminator: a run can be at `Ret`.
    keys.into_iter()
        .filter(|(_, k)| from.contains(&(k.body, k.block, k.at)))
        .map(|(n, _)| n)
        .collect()
}

/// The `Main` node of each `Return` of body `bid` (`b`) on the normal path.
fn return_nodes(
    table: &nodes::NodeTable,
    bid: weft_ir::BodyId,
    b: &weft_ir::Body,
) -> Vec<weft_facts::NodeId> {
    b.blocks
        .iter()
        .enumerate()
        .filter(|(_, x)| !x.cleanup && matches!(x.term.kind, weft_ir::TermKind::Return))
        .filter_map(|(i, _)| {
            table.get(nodes::NodeKey {
                body: bid,
                block: weft_ir::BlockId(u32::try_from(i).unwrap_or(u32::MAX)),
                at: nodes::TERM,
                phase: nodes::Phase::Main,
                dest: nodes::NORMAL,
            })
        })
        .collect()
}

/// The tasks of the calls that stand for the code of a clause of a local
/// handler (`templates::WaitTask`): they are no tasks of the body that run
/// while it runs a value of its interface (`Run::during`).
fn clause_task_ids(
    waits: &[templates::WaitTask],
) -> std::collections::BTreeSet<weft_facts::TaskId> {
    waits.iter().flat_map(|w| [w.task, w.back]).collect()
}

/// The values of the interface (index, capture) after whose run the body
/// can perform an operation or abort (`Run::then`, follow-up F19.4): a node
/// after a run node of `run_at` (not the run node itself, whose aborts are
/// those of the value) has `may_abort`, `performs_at`, or `escapes_at` of an
/// effect other than `Async`; and the values of `inherited` (a callee runs
/// the value with code after it).
fn then_runs(
    facts: &FnFacts,
    run_at: &[(u32, bool, weft_facts::NodeId)],
    inherited: &[(u32, bool)],
) -> Vec<(u32, bool)> {
    let mut acts = vec![false; facts.nodes.len()];
    let mut mark = |n: weft_facts::NodeId| {
        if let Some(x) = acts.get_mut(n.index()) {
            *x = true;
        }
    };
    facts.may_abort.iter().copied().for_each(&mut mark);
    facts.performs_at.iter().for_each(|&(n, _)| mark(n));
    facts
        .escapes_at
        .iter()
        .filter(|(_, e)| e != "Async")
        .for_each(|&(n, _)| mark(n));
    let mut succ: std::collections::HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> =
        std::collections::HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let mut out: Vec<(u32, bool)> = inherited.to_vec();
    for &(j, cap, n) in run_at {
        if out.contains(&(j, cap)) {
            continue;
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut work: Vec<weft_facts::NodeId> = succ.get(&n).cloned().unwrap_or_default();
        let mut hit = false;
        while let Some(m) = work.pop() {
            if !seen.insert(m) {
                continue;
            }
            if acts.get(m.index()).copied().unwrap_or(false) {
                hit = true;
                break;
            }
            work.extend(succ.get(&m).into_iter().flatten().copied());
        }
        if hit {
            out.push((j, cap));
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The values of the interface (index, capture) that the body can hold
/// across an abort before it runs them (`Run::before`): a path from node
/// `start` (the entry) reaches a node with `may_abort`, `performs_at`, or
/// `escapes_at` of an effect other than `Async` (not an operation of a local
/// handler of the body, which aborts only its handled body; a node of
/// `captured` performs through a captured capability), and passes no run
/// node of
/// the value in `run_at`. A node of `own` for the value is a node of a run of
/// it: its aborts are those of the run, so it does not count (a callee
/// that runs the value gives its own `before` in `inherited`). The values of
/// `inherited` are in the result too.
fn before_runs(
    facts: &FnFacts,
    start: weft_facts::NodeId,
    run_at: &[(u32, bool, weft_facts::NodeId)],
    own: &[(u32, bool, weft_facts::NodeId)],
    captured: &std::collections::BTreeSet<weft_facts::NodeId>,
    inherited: &[(u32, bool)],
) -> Vec<(u32, bool)> {
    use std::collections::{BTreeSet, HashMap};
    // An operation of a local handler of the body (`performs_at`, not
    // through a captured capability, with no `escapes_at`) aborts only the
    // values of its handled body (`spared_at` in the spec): the parameters
    // stay in the frame, so it does not count. An operation through a
    // captured capability can abort the frame of the closure body.
    let escapes: BTreeSet<weft_facts::NodeId> = facts
        .escapes_at
        .iter()
        .filter(|(_, e)| e != "Async")
        .map(|&(n, _)| n)
        .collect();
    let local: BTreeSet<weft_facts::NodeId> = facts
        .performs_at
        .iter()
        .map(|&(n, _)| n)
        .filter(|n| !escapes.contains(n) && !captured.contains(n))
        .collect();
    let mut acts = vec![false; facts.nodes.len()];
    let mut mark = |n: weft_facts::NodeId| {
        if let Some(x) = acts.get_mut(n.index()) {
            *x = true;
        }
    };
    facts
        .may_abort
        .iter()
        .chain(facts.performs_at.iter().map(|(n, _)| n))
        .copied()
        .filter(|n| !local.contains(n))
        .for_each(&mut mark);
    escapes.iter().copied().for_each(&mut mark);
    let mut succ: HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let keys: BTreeSet<(u32, bool)> = run_at.iter().map(|&(j, c, _)| (j, c)).collect();
    let mut out: Vec<(u32, bool)> = inherited.to_vec();
    for key in keys {
        if out.contains(&key) {
            continue;
        }
        let stops: BTreeSet<weft_facts::NodeId> = run_at
            .iter()
            .filter(|&&(j, c, _)| (j, c) == key)
            .map(|&(_, _, n)| n)
            .collect();
        let mine: BTreeSet<weft_facts::NodeId> = own
            .iter()
            .filter(|&&(j, c, _)| (j, c) == key)
            .map(|&(_, _, n)| n)
            .chain(stops.iter().copied())
            .collect();
        let mut seen = BTreeSet::new();
        let mut work = vec![start];
        let mut hit = false;
        while let Some(m) = work.pop() {
            if !seen.insert(m) {
                continue;
            }
            if !mine.contains(&m) && acts.get(m.index()).copied().unwrap_or(false) {
                hit = true;
                break;
            }
            if stops.contains(&m) {
                continue;
            }
            work.extend(succ.get(&m).into_iter().flatten().copied());
        }
        if hit {
            out.push(key);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The nodes of the performs through a captured capability of a closure
/// body (`Handlers::cap_performs`): their operation can abort the frame of
/// the body (`before_runs`).
fn cap_nodes(
    hx: &crate::analysis::clause::Handlers,
) -> std::collections::BTreeSet<weft_facts::NodeId> {
    hx.cap_performs.iter().map(|&(n, _, _)| n).collect()
}

/// The `Main` node of each copy of each `UnwindExit` of body `bid` (`b`):
/// the nodes where an abort leaves the body (follow-up F19.3). An abort of
/// a handled body or of a scope body goes on through the cleanup chain of
/// its site, so only the `UnwindExit` of the entry body ends a path.
fn abort_exit_nodes(
    table: &nodes::NodeTable,
    bid: weft_ir::BodyId,
    b: &weft_ir::Body,
) -> Vec<weft_facts::NodeId> {
    b.blocks
        .iter()
        .enumerate()
        .filter(|(_, x)| matches!(x.term.kind, weft_ir::TermKind::UnwindExit))
        .flat_map(|(i, _)| {
            let block = weft_ir::BlockId(u32::try_from(i).unwrap_or(u32::MAX));
            table
                .copies(bid, block)
                .into_iter()
                .filter_map(move |dest| {
                    table.get(nodes::NodeKey {
                        body: bid,
                        block,
                        at: nodes::TERM,
                        phase: nodes::Phase::Main,
                        dest,
                    })
                })
        })
        .collect()
}

/// The templates of the `scope` of scope `k` at the end of block `block`,
/// whose `Main` node is `n`, from the state `st` before it (plan stage F18,
/// `docs/ir.md` 6.4 and 6.5): `Main`; the scope body, with the states of
/// its analysis from the state before the `scope`; then `Exit` in the state
/// at the end of the scope body, and `FrameEnd` in the state after it.
fn emit_scope(
    em: &mut templates::Em<'_>,
    table: &nodes::NodeTable,
    frames: &frames::Frames,
    st: &crate::analysis::State,
    block: weft_ir::BlockId,
    n: weft_facts::NodeId,
    (k, dest): (weft_ir::ScopeId, &weft_ir::Place),
) -> Result<(), alpha::AlphaError> {
    use nodes::{NodeKey, Phase, NORMAL, TERM};
    let site = em.body;
    let p = em.p;
    let out = crate::analysis::tasks::scope_run(&mut em_cx(em), st, k)?;
    let sb = out.body;
    let sbody = p
        .body(sb)
        .ok_or_else(|| alpha::AlphaError::BadPlace(format!("no body b{}", sb.0)))?;
    let may_abort = !frames.dests(site, block).is_empty();
    templates::scope_main(em, n, sb, may_abort)?;
    let saved = (em.ret_places.take(), em.cleanup, em.skip_s);
    em.body = sb;
    let r = emit_blocks(em, table, frames, &out.states, sbody);
    em.body = site;
    em.ret_places = saved.0;
    em.cleanup = saved.1;
    em.skip_s = saved.2;
    r?;
    let at = |phase| NodeKey {
        body: site,
        block,
        at: TERM,
        phase,
        dest: NORMAL,
    };
    if let (Some(x), Some(ex)) = (table.get(at(Phase::Exit)), &out.exit) {
        em.holders.before(x, ex, em.facts);
        templates::scope_exit(em, x, ex, sb, dest, &out.value)?;
    }
    if let Some(fe) = table.get(at(Phase::FrameEnd)) {
        em.holders.before(fe, &out.after, em.facts);
    }
    Ok(())
}

/// Adds the parts that the operands `ops` of one node of body `bid` read to
/// [`Em::taken`](templates::Em::taken): one node moves them together.
fn take_parts(em: &mut templates::Em<'_>, bid: weft_ir::BodyId, ops: &[&weft_ir::Operand]) {
    for op in ops {
        if let weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) = op {
            if let Ok(Some(part)) = crate::analysis::transfer::move_path(em.p, bid, q) {
                em.taken.push(part);
            }
        }
    }
}

/// What a statement is for the binds of a pattern.
enum Bind {
    /// A bind of a pattern that reads the part `path` of a local: a move if
    /// the bool is true.
    Part(crate::analysis::Key, Vec<crate::analysis::PathStep>, bool),
    /// A `Consume` of a part: a part of the pattern that ends with no
    /// bind (a variant with no payload). It is a moved part of the run.
    Consumed(crate::analysis::Key, Vec<crate::analysis::PathStep>),
    /// A statement that the binds of a pattern can have between them
    /// (`Live`, `Dead`, the `Consume` of a whole local).
    Keep,
    /// Another statement: the binds of the pattern end.
    Other,
}

/// What statement `s` of body `body` is for the binds of a pattern. A bind
/// of a pattern (`docs/ir.md` 5.13) gives a whole local the value of a part
/// (a move, a copy or a borrow) with the origin of the local itself: the
/// span of the name in the pattern.
fn pattern_bind(
    p: &weft_ir::Program,
    bid: weft_ir::BodyId,
    body: &weft_ir::Body,
    s: &weft_ir::Stmt,
) -> Result<Bind, alpha::AlphaError> {
    use weft_ir::{Operand, Rvalue, StmtKind};
    let (dest, q, moves) = match &s.kind {
        StmtKind::Consume(q) if !q.proj.is_empty() => {
            return Ok(match crate::analysis::transfer::move_path(p, bid, q)? {
                Some((k, path)) => Bind::Consumed(k, path),
                None => Bind::Keep,
            });
        }
        StmtKind::Live(_) | StmtKind::Dead(_) | StmtKind::Consume(_) => return Ok(Bind::Keep),
        StmtKind::Assign(dest, Rvalue::Use(Operand::Move(q))) => (dest, q, true),
        StmtKind::Assign(dest, Rvalue::Use(Operand::Copy(q)) | Rvalue::Ref(q)) => (dest, q, false),
        _ => return Ok(Bind::Other),
    };
    let named = body
        .locals
        .get(dest.local.index())
        .is_some_and(|d| d.origin.span == s.origin.span);
    if !dest.proj.is_empty() || q.proj.is_empty() || !named {
        return Ok(Bind::Other);
    }
    match crate::analysis::transfer::move_path(p, bid, q)? {
        Some((k, path)) => Ok(Bind::Part(k, path, moves)),
        None => Ok(Bind::Other),
    }
}

/// True if statement `s` copies a part that can be a `once` closure in
/// state `st`: the copy moves the part ([`templates::once_read`]).
///
/// # Errors
///
/// The errors of α.
fn copy_once(
    em: &mut templates::Em<'_>,
    st: &crate::analysis::State,
    s: &weft_ir::Stmt,
) -> Result<bool, alpha::AlphaError> {
    use weft_ir::{Operand, Rvalue, StmtKind};
    match &s.kind {
        StmtKind::Assign(_, Rvalue::Use(Operand::Copy(q))) => templates::once_read(em, st, q),
        _ => Ok(false),
    }
}

/// The context of the transfer functions for the emitter `em`.
const fn em_cx<'b>(em: &'b mut templates::Em<'_>) -> crate::analysis::Cx<'b> {
    crate::analysis::Cx {
        p: em.p,
        tys: em.tys,
        facts: em.facts,
        roots: em.roots,
        sums: em.sums,
        cycles: em.cycles,
        hx: em.hx,
    }
}

/// The scope of a program (plan §2.6).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scope {
    /// The groups of each body, in the order of [`Analysis::bodies`]. A body
    /// with no IR uses no group.
    pub bodies: Vec<Groups>,
    /// The groups that the program uses: the union of [`Scope::bodies`].
    pub used: Groups,
    /// Why the old pipeline checks the program, or `None` if the program is
    /// in scope. A program with a body that the fact generator does not
    /// support can have [`Scope::pending`] too (rule G of plan stage R0z):
    /// then the check clears the fallback if the `ir` pipeline finds an
    /// error.
    pub fallback: Option<String>,
    /// A program with a construct that the facts do not model (stage R0g):
    /// the `ir` pipeline checks it only if it rejects it. Else it refuses
    /// it (W0708), for this reason (`weft_check::check_analysis`).
    pub pending: Option<Pending>,
}

/// A program that the `ir` pipeline checks only if it rejects it (stage
/// R0g, [`Scope::pending`]).
#[derive(Clone, Debug, Default)]
pub struct Pending {
    /// Why the facts are not whole: the reason of the fallback if the `ir`
    /// pipeline finds no error.
    pub reason: String,
    /// The facts of the program with the copies of stage R0k-c1
    /// (`instantiate::instantiate_kont`), if each construct with no full
    /// facts is a `resume` of a captured continuation and the copies cover
    /// each one. The check uses them only if the `ir` facts without the
    /// copies find no error (so no program that is in scope changes): then
    /// the `ir` pipeline checks the program with them.
    pub copy: Option<Box<IrFacts>>,
    /// The program has a body whose analysis stops (rule G of plan stage
    /// R0z, [`Scope::fallback`] is set too): each error of the `ir` facts is
    /// an error of a rule of Z1, so it closes the fallback only if the old
    /// pipeline rejects the program too.
    pub rule_g: bool,
    /// The facts of the program with the copies of the closure runs (plan
    /// stage R0z C16, `instantiate::instantiate_weak_runs`), if the facts of
    /// the program with the copies of the callees are not full and these are.
    /// The check uses them only if the program goes to the old pipeline
    /// without them (`weft_check::check_analysis`); their check decides
    /// (plan stage R0zrm removed the refusal R-WERR).
    pub weak: Option<Box<IrFacts>>,
    /// The program is in scope only by the markers of plan stages R0z C10,
    /// NREF and RCODE-P3 (R-SELF-ALONE and R-NKALONE, `clause::alone`): each
    /// note of the program is a marker (`clause::is_marker`: the self form,
    /// the nested slot of a known value in a body with a local that is not
    /// plain, or a clear frame of code of a caller), and [`Pending::reason`]
    /// is the reason of main of the first marker (`clause::main_of`). The
    /// `ir` facts are full, and their check decides (`weft_check::check_analysis`;
    /// plan stage R0zrm removed the refusal R-SELF-AGREE).
    pub markers_only: bool,
    /// The facts of the part view of plan stage R0z Z6 Part C (the copies of
    /// the callees and the dispatch of a field value,
    /// `instantiate::instantiate_part`), if the facts of the program with the
    /// copies of the callees are not full and these are. The check uses them
    /// as it uses [`Pending::weak`], and before it. A program with these
    /// facts has no [`Pending::weak`].
    pub part: Option<Box<IrFacts>>,
    /// The facts of the program with the copies of stage R0k-c1, if each
    /// construct with no full facts is a `resume` of a captured continuation
    /// and the program gets copies. The copies can cover only some of these
    /// constructs: a component whose emit has no note left has full facts.
    /// If the facts without the copies find an error, the check gives the
    /// result of these facts when they find each of those errors (a
    /// rejection is always sound; `weft_check::check_analysis`). The split
    /// of the components (`components_split`) takes the same program. Else
    /// the check goes on as without them.
    pub copy_part: Option<Box<IrFacts>>,
}

impl PartialEq for Pending {
    fn eq(&self, other: &Self) -> bool {
        self.reason == other.reason
            && self.rule_g == other.rule_g
            && self.copy.is_some() == other.copy.is_some()
            && self.weak.is_some() == other.weak.is_some()
            && self.markers_only == other.markers_only
            && self.part.is_some() == other.part.is_some()
            && self.copy_part.is_some() == other.copy_part.is_some()
    }
}

impl Eq for Pending {}

impl Scope {
    /// True if the `ir` pipeline checks the program.
    pub const fn in_scope(&self) -> bool {
        self.fallback.is_none()
    }
}

/// The result of the `ir` pipeline for a program in scope.
#[derive(Clone, Debug)]
pub struct IrFacts {
    /// The facts of each body, in the order of [`Analysis::bodies`].
    pub bodies: Vec<BodyFacts>,
    /// The diagnostics: those of `typeck` and of the item checks, those of
    /// the builder (W0315), and those of the fact generator and of its
    /// effect inference (W0204 stores, W0701, W0706).
    pub diags: Vec<Diagnostic>,
    /// The signatures, by [`crate::FnId`] ([`ir_sigs`]): a function whose
    /// summary comes from its body has the `EffectSig` of its summary
    /// (`crate::analysis::sig::to_effect_sig`, `docs/ir.md` 6.8); a
    /// function whose body has no IR has the row of the worst case of its
    /// declaration; the other functions keep their declaration. No row comes
    /// from the old inference (plan stage R0i).
    pub sigs: Vec<crate::FnSig>,
    /// The functions whose body has no IR, and with rule G of plan stage
    /// R0z the functions whose body stops or reaches such a body. Their
    /// signature in [`IrFacts::sigs`] is the worst case of their
    /// declaration, so `weft-gate sigdiff` does not compare it.
    pub no_ir: Vec<crate::FnId>,
    /// The errors of the rules of plan stage R0z (Z1), apart from
    /// [`IrFacts::diags`] (each one has its own place here, so an error of
    /// the check with the same code, span and text stays an error of the
    /// check). The check uses them only for a program that the `ir`
    /// pipeline sends to the old pipeline without them, and only if the old
    /// pipeline rejects the program too (`weft_check::check_analysis`). For
    /// a program of rule G ([`Pending::rule_g`]) [`IrFacts::diags`] is a part
    /// of Z1 too.
    pub z1: Vec<Diagnostic>,
}

/// Why the check refuses a program whose IR breaks a rule of the verifier
/// (`docs/ir.md` section 4). The proofs and the interpreter take only an IR
/// that keeps the rules, so such a program would pass the check and not run.
fn broken_ir(broken: &[weft_ir::verify::Broken]) -> Option<String> {
    broken
        .first()
        .map(|b| format!("the IR breaks a rule of the verifier: {b}"))
}

/// The text of a list of groups that are off: `group A`, or
/// `group A, group C and group D`.
fn off_text(off: Groups) -> String {
    let names: Vec<String> = off.iter().map(|g| format!("group {g}")).collect();
    match names.as_slice() {
        [] => String::new(),
        [one] => format!("the program uses {one}, which is off"),
        [rest @ .., last] => format!(
            "the program uses {} and {last}, which are off",
            rest.join(", ")
        ),
    }
}

/// Runs the `ir` pipeline on the analysis `a`, with the groups `on` and the
/// fact generator `emit`. `kept` holds the diagnostics of the analysis that
/// the `ir` pipeline keeps (`docs/ir.md` 2.4). `no_runtime`: no root handler
/// serves an effect (W0118).
///
/// The pipeline reads the program, the declarations of the bodies
/// ([`Analysis::decls`]) and the THIR tables. It does not read the facts of
/// the old lowering or the signatures of the old inference (plan stage
/// R0i): the signatures come from the summaries of the IR and from the
/// declarations ([`ir_sigs`]).
///
/// Returns the scope of the program and, if it is in scope, its facts and
/// diagnostics.
pub(crate) fn run(
    a: &Analysis,
    on: Groups,
    emit: Emit,
    kept: Vec<Diagnostic>,
    no_runtime: bool,
) -> (Scope, Option<IrFacts>) {
    let built = site_view(a, irbuild::build(a));
    let _ = crate::analysis::clause::take_z1_sink();
    let _closed = frames::ClosedFns::enter(closed_fns(a, &built));
    let bodies = scope::groups(&built);
    let used = bodies.iter().fold(Groups::NONE, |g, b| g.union(*b));
    let mut s = Scope {
        bodies,
        used,
        fallback: None,
        pending: None,
    };
    if let Some(e) = built.entries.iter().find_map(|e| match &e.outcome {
        Outcome::Unsupported(u) => Some((e, *u)),
        _ => None,
    }) {
        s.fallback = Some(format!(
            "the builder does not lower `{}`: {}",
            e.0.name,
            e.1.construct.name()
        ));
        return (s, None);
    }
    let off = used.minus(on);
    if !off.is_empty() {
        s.fallback = Some(off_text(off));
        return (s, None);
    }
    // With no group on (`--groups` with no letter), no program is in
    // scope: also a program whose bodies have no IR and use no group.
    if on.is_empty() {
        s.fallback = Some("no construct group is on".to_string());
        return (s, None);
    }
    // A body with no IR has no facts. The program stays in scope only if it
    // reports an error for the reason (`irbuild::Entry::reported`): else no
    // pipeline checks the body (stage F10-fix, hole H-B).
    if let Some(e) = built
        .entries
        .iter()
        .find(|e| matches!(e.outcome, Outcome::NoIr(_)) && !e.reported)
    {
        let why = match e.outcome {
            Outcome::NoIr(n) => n.reason(),
            _ => "",
        };
        s.fallback = Some(format!(
            "`{}` has no IR ({why}), and the program reports no error for it",
            e.name
        ));
        return (s, None);
    }
    if let Some(why) = broken_ir(&built.broken) {
        s.fallback = Some(why);
        return (s, None);
    }
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let mut emitted = std::cell::RefCell::new(Vec::new());
    let mut effects = std::cell::RefCell::new(Vec::new());
    let mut on_abort = std::cell::RefCell::new(None);
    let _ = crate::analysis::clause::take_pending();
    let first = {
        let input = Input {
            analysis: a,
            built: &built,
            scope: &s,
            diags: &emitted,
            effects: &effects,
            no_runtime,
            on_abort: &on_abort,
        };
        emit(&input, &mut facts)
    };
    let mut built = built;
    // R-SELF-ALONE of plan stage R0z C10 holds only for a first emit with no
    // failed body.
    let first_ok = first.is_ok();
    if let Err(u) = first {
        let _ = crate::analysis::clause::take_pending();
        // A call that a local handler serves with a function value or a
        // reference: the callee gets a copy at the call (stage R0k-a).
        let inst = instantiate::wanted(&u)
            .then(|| instantiate::instantiate(&built))
            .flatten();
        let Some(inst) = inst else {
            // The part view goes only with a reason that wants the copies,
            // as `components_built` and `reasons` take it (one program for
            // `check`, the fact oracle, `run` and `test`).
            if !instantiate::wanted(&u) {
                return rule_g(a, &built, s, u.to_string(), kept, no_runtime);
            }
            return part_or(
                a,
                &built,
                (s, u.to_string()),
                (kept, no_runtime),
                emit,
                rule_g,
            );
        };
        facts = a.decls.iter().map(seed).collect();
        emitted = std::cell::RefCell::new(Vec::new());
        effects = std::cell::RefCell::new(Vec::new());
        on_abort = std::cell::RefCell::new(None);
        let _ = crate::analysis::clause::take_z1_sink();
        let second = {
            let input = Input {
                analysis: a,
                built: &inst.built,
                scope: &s,
                diags: &emitted,
                effects: &effects,
                no_runtime,
                on_abort: &on_abort,
            };
            let _weak = inst
                .weak_ok
                .then(crate::analysis::transfer::WeakRowOps::enter);
            emit(&input, &mut facts)
        };
        if let Err(u2) = second {
            let _ = crate::analysis::clause::take_pending();
            let why = u2.to_string();
            return part_or(
                a,
                &built,
                (s, why),
                (kept, no_runtime),
                emit,
                weak_or_rule_g,
            );
        }
        // A copy that brings in a construct with no full facts (stage R0g,
        // `Scope::pending`): the weak form of that construct can reject a
        // clean program (`rv_p04_c2_multi_ok`, D5). The copy does not apply,
        // and the program keeps its fallback.
        if let Some(p2) = crate::analysis::clause::take_pending().first() {
            let why = format!("{u} (with the copies of the callees: {p2})");
            return part_or(
                a,
                &built,
                (s, why),
                (kept, no_runtime),
                emit,
                weak_or_rule_g,
            );
        }
        built = inst.built;
    }
    // A construct that the facts do not model: the check decides (stage
    // R0g). A `resume` of a captured continuation can get a copy of the
    // closure body at its run (stage R0k-c1): the check takes those facts if
    // the facts without the copies find no error.
    // The errors of the rules of Z1 of the emit of these facts.
    let z1 = crate::analysis::clause::take_z1_sink();
    // A program whose only notes are the markers of the self form of plan
    // stage R0z C10 has full facts (R-SELF-ALONE, `clause::alone`). It gets a
    // pending record with the reason of main and `Pending::markers_only`:
    // the check of the `ir` facts decides. Each marker is the reason of main,
    // so the copy views below and the fallback are those of main.
    // The reason of the record is the note of main of the first marker
    // (`clause::main_of`).
    let (pend, self_alone) = if first_ok {
        let raw = crate::analysis::clause::take_pending_raw();
        let only = crate::analysis::clause::only_markers(&raw)
            .then(|| {
                raw.first()
                    .and_then(|u| crate::analysis::clause::main_of(&u.reason))
            })
            .flatten();
        (crate::analysis::clause::alone(raw), only)
    } else {
        (crate::analysis::clause::take_pending(), None)
    };
    if let Some(main) = self_alone {
        s.pending = Some(Pending {
            reason: main.reason,
            copy: None,
            rule_g: false,
            weak: None,
            markers_only: true,
            part: None,
            copy_part: None,
        });
    }
    if let Some(u) = pend.first() {
        let kont = pend
            .iter()
            .all(|x| x.reason == crate::analysis::clause::KONT_CAPTURED);
        // A perform whose rest of the handled body the facts do not find
        // (F17): the copies of the closure bodies at their runs can put the
        // perform at a node of the handled body (plan stage R0z Z3, part f).
        let rest = pend.iter().all(|x| copy_reasons(&x.reason));
        let (copy, copy_part) = if kont {
            match kont_view(a, &built, &s, no_runtime, kept.clone()) {
                Some((f, true)) => (Some(f.clone()), Some(f)),
                Some((f, false)) => (None, Some(f)),
                None => (None, None),
            }
        } else if rest {
            (rest_view(a, &built, &s, no_runtime, kept.clone()), None)
        } else {
            (None, None)
        };
        s.pending = Some(Pending {
            reason: u.to_string(),
            copy,
            copy_part,
            rule_g: false,
            weak: None,
            markers_only: false,
            part: None,
        });
    }
    let out = finish(
        a,
        &built,
        facts,
        (kept, z1),
        (emitted, effects, on_abort),
        no_runtime,
    );
    (s, Some(out))
}

/// The program of `built` with the copies of the closure runs (plan stage
/// R0z C16, `instantiate::instantiate_weak_runs`), if the view with these
/// copies can apply: the one choice of the view for [`run`],
/// [`components_built`] and [`reasons`].
///
/// The view is the third one. It applies only to a program whose first
/// facts stop with a reason of the copies of the callees
/// (`instantiate::wanted`), and whose facts with those copies are not full.
/// The callers test both. So no program that is in scope without the view
/// changes.
fn weak_inst(built: &Built) -> Option<instantiate::Instantiated> {
    instantiate::instantiate_weak_runs(built)
}

/// The facts of the program `built` with the copies of the closure runs
/// ([`weak_inst`]), if they are full: the emit has no error, no construct
/// with no full facts and no pending escape (plan stage R0z C16).
fn weak_view(
    a: &Analysis,
    built: &Built,
    s: &Scope,
    no_runtime: bool,
    kept: Vec<Diagnostic>,
) -> Option<Box<IrFacts>> {
    let inst = weak_inst(built)?;
    let _ = crate::analysis::clause::take_pending();
    let _ = crate::analysis::clause::take_z1_sink();
    let _weak = inst
        .weak_ok
        .then(crate::analysis::transfer::WeakRowOps::enter);
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let emitted = std::cell::RefCell::new(Vec::new());
    let effects = std::cell::RefCell::new(Vec::new());
    let on_abort = std::cell::RefCell::new(None);
    let third = {
        let input = Input {
            analysis: a,
            built: &inst.built,
            scope: s,
            diags: &emitted,
            effects: &effects,
            no_runtime,
            on_abort: &on_abort,
        };
        emit(&input, &mut facts)
    };
    let left = crate::analysis::clause::take_pending();
    // The view gives the program full facts or nothing: the check uses no
    // error of Z1 there.
    let z1 = crate::analysis::clause::take_z1_sink();
    if third.is_err() || !left.is_empty() {
        return None;
    }
    let out = finish(
        a,
        &inst.built,
        facts,
        (kept, z1),
        (emitted, effects, on_abort),
        no_runtime,
    );
    let _ = crate::analysis::clause::take_pending();
    Some(Box::new(out))
}

/// The next step of [`run`] for a program whose facts with the copies of
/// the callees are not full: [`rule_g`], or [`weak_or_rule_g`] (plan stage
/// R0z C16).
type NotFull =
    fn(&Analysis, &Built, Scope, String, Vec<Diagnostic>, bool) -> (Scope, Option<IrFacts>);

/// The facts of an emit on a program with copies ([`part_view`]).
struct ViewEmit {
    /// The facts of each body.
    facts: Vec<FnFacts>,
    /// The diagnostics, the effects and the `W0118` rows of the emit.
    cells: EmitCells,
    /// The errors of the rules of Z1 of the emit.
    z1: Vec<Diagnostic>,
}

/// The program of the part view of plan stage R0z Z6 Part C
/// ([`instantiate::instantiate_part`]) and the facts of `emit` on it, if
/// the facts are full: the emit has no error and no construct with no full
/// facts. This is the one choice of the part view: [`run`],
/// [`components_built`] and [`reasons`] take it from here.
///
/// The part view is the second view of the copies (the main-first view):
///
/// 1. The view of main ([`instantiate::instantiate`]). If its facts are
///    full, the `ir` pipeline checks that program, and the part view is not
///    made. So no program that is in scope with the copies of main changes.
/// 2. Else the part view, if its facts are full ([`Pending::part`]). The
///    check takes it only where the program goes to the old pipeline.
/// 3. Else the view of the closure runs ([`weak_or_rule_g`],
///    [`Pending::weak`]), in the same way.
/// 4. Else the old pipeline.
///
/// The caller tests that the first facts stop with a reason of the copies
/// of the callees (`instantiate::wanted`) and that the facts of the view of
/// main are not full.
fn part_view(
    a: &Analysis,
    built: &Built,
    s: &Scope,
    no_runtime: bool,
    emit: Emit,
) -> Option<(instantiate::Instantiated, ViewEmit)> {
    let inst = instantiate::instantiate_part(built)?;
    let out = view_emit(a, &inst, s, no_runtime, emit)?;
    Some((inst, out))
}

/// The facts of `emit` on the program with copies `inst`, if they are full
/// (no error and no construct with no full facts). The sinks of the emit
/// (the pending constructs, the errors of Z1) are empty after it.
fn view_emit(
    a: &Analysis,
    inst: &instantiate::Instantiated,
    s: &Scope,
    no_runtime: bool,
    emit: Emit,
) -> Option<ViewEmit> {
    let _ = crate::analysis::clause::take_pending();
    let _ = crate::analysis::clause::take_z1_sink();
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let cells: EmitCells = (
        std::cell::RefCell::new(Vec::new()),
        std::cell::RefCell::new(Vec::new()),
        std::cell::RefCell::new(None),
    );
    let result = {
        let input = Input {
            analysis: a,
            built: &inst.built,
            scope: s,
            diags: &cells.0,
            effects: &cells.1,
            no_runtime,
            on_abort: &cells.2,
        };
        let _weak = inst
            .weak_ok
            .then(crate::analysis::transfer::WeakRowOps::enter);
        emit(&input, &mut facts)
    };
    let left = crate::analysis::clause::take_pending();
    let z1 = crate::analysis::clause::take_z1_sink();
    (result.is_ok() && left.is_empty()).then_some(ViewEmit { facts, cells, z1 })
}

/// The step of [`run`] for a program whose facts with the copies of the
/// callees are not full (the reason `why`).
///
/// If the facts of the part view are full ([`part_view`], plan stage R0z Z6
/// Part C), the result is the result of [`rule_g`], and the pending record
/// of the scope has the facts of the part view ([`Pending::part`]); the
/// view of the closure runs of plan stage R0z C16 is not made. Else the
/// result is that of `next`. As for [`Pending::weak`], the check takes the
/// part view only where the program goes to the old pipeline
/// (`weft_check::driver`), and its verdict decides.
fn part_or(
    a: &Analysis,
    built: &Built,
    (s, why): (Scope, String),
    (kept, no_runtime): (Vec<Diagnostic>, bool),
    emit: Emit,
    next: NotFull,
) -> (Scope, Option<IrFacts>) {
    let Some((inst, v)) = part_view(a, built, &s, no_runtime, emit) else {
        return next(a, built, s, why, kept, no_runtime);
    };
    let facts = finish(
        a,
        &inst.built,
        v.facts,
        (kept.clone(), v.z1),
        v.cells,
        no_runtime,
    );
    let _ = crate::analysis::clause::take_pending();
    let (mut s, out) = rule_g(a, built, s, why.clone(), kept, no_runtime);
    let part = Some(Box::new(facts));
    match s.pending.as_mut() {
        Some(p) => p.part = part,
        None => {
            s.pending = Some(Pending {
                reason: why,
                rule_g: true,
                part,
                ..Pending::default()
            });
        }
    }
    (s, out)
}

/// [`rule_g`] for a program whose facts with the copies of the callees are
/// not full (the reason `why`), with the facts of the view of the closure
/// runs ([`weak_view`], [`Pending::weak`]) if they are full (plan stage R0z
/// C16).
///
/// The result is the result of [`rule_g`]: the program keeps the fallback
/// `why`, and the errors of rule G reject it as before. The check takes the
/// view only if rule G does not reject the program
/// (`weft_check::check_analysis`). With Z1 off [`rule_g`] gives no facts: the
/// scope then gets a pending record that has only the view.
fn weak_or_rule_g(
    a: &Analysis,
    built: &Built,
    s: Scope,
    why: String,
    kept: Vec<Diagnostic>,
    no_runtime: bool,
) -> (Scope, Option<IrFacts>) {
    let weak = weak_view(a, built, &s, no_runtime, kept.clone());
    let (mut s, out) = rule_g(a, built, s, why.clone(), kept, no_runtime);
    if let Some(w) = weak {
        match s.pending.as_mut() {
            Some(p) => p.weak = Some(w),
            None => {
                s.pending = Some(Pending {
                    reason: why,
                    copy: None,
                    rule_g: true,
                    weak: Some(w),
                    markers_only: false,
                    part: None,
                    copy_part: None,
                });
            }
        }
    }
    (s, out)
}

/// Rule G of plan stage R0z (Z1): the errors that do not need a body that
/// the fact generator does not support.
///
/// The fact generator runs on each body of `built` ([`emit_each`]). A body
/// that it does not support gets the worst case of its declaration for its
/// callers (stage R0b). A body that reaches such a body (through a call, a
/// function item as a value, or an `on abort` function) can get an error of
/// that worst case, so it gets the facts of its declaration only. The other
/// bodies get their facts. These errors are the errors of the `ir`
/// pipeline:
///
/// - the errors of the facts of the other bodies, and of their fact
///   generation;
/// - the errors of `typeck` and of the item checks (`kept`), and of the
///   builder;
/// - the errors that the analysis of a body that it does not support found
///   before it stopped (rule C, `crate::analysis::clause::note_error`), if no
///   callee of that body reaches such a body;
/// - the structural checks of rules A and D on the bodies that reach such a
///   body ([`checks::task_konts`], [`checks::own_op_escapes`],
///   [`checks::local_escapes`]), and of rule F ([`checks::twice_resumed`]).
///
/// The program keeps the fallback `why` ([`Scope::fallback`]), and it gets
/// [`Scope::pending`] with the same reason and [`Pending::rule_g`]. Without
/// Z1 the program is a fallback, so each error here is an error of Z1: the
/// errors of the rules of A to F go to [`IrFacts::z1`], and the others to
/// [`IrFacts::diags`]. The check rejects the program with them only if the
/// old pipeline rejects it too; then it clears the fallback
/// (`weft_check::check_analysis`). Else the old pipeline checks the program.
/// With Z1 off ([`crate::analysis::clause::set_z1`]) the program gets the
/// fallback at once.
fn rule_g(
    a: &Analysis,
    built: &Built,
    mut s: Scope,
    why: String,
    kept: Vec<Diagnostic>,
    no_runtime: bool,
) -> (Scope, Option<IrFacts>) {
    // With Z1 off the program keeps the fallback, as before Z1.
    if !crate::analysis::clause::z1_on() {
        s.fallback = Some(why);
        return (s, None);
    }
    let _ = crate::analysis::clause::take_pending();
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let emitted = std::cell::RefCell::new(Vec::new());
    let effects = std::cell::RefCell::new(Vec::new());
    let on_abort = std::cell::RefCell::new(None);
    let each = {
        let input = Input {
            analysis: a,
            built,
            scope: &s,
            diags: &emitted,
            effects: &effects,
            no_runtime,
            on_abort: &on_abort,
        };
        emit_each(&input, &mut facts, false)
    };
    let _ = crate::analysis::clause::take_pending();
    let _ = crate::analysis::clause::take_pending_escapes();
    let failed: std::collections::BTreeSet<usize> = each.failed.iter().map(|(i, _)| *i).collect();
    let (reach, callees) = reaching(a, built, &failed);
    for (i, f) in facts.iter_mut().enumerate() {
        if reach.contains(&i) {
            if let Some(d) = a.decls.get(i) {
                *f = seed(d);
            }
        }
    }
    let mut diags: Vec<Diagnostic> = kept;
    diags.extend(built.diags.iter().cloned());
    let comps: Vec<weft_ir::BodyId> = reach
        .iter()
        .filter_map(|&i| match built.entries.get(i).map(|e| &e.outcome) {
            Some(Outcome::Built(b)) => Some(component(built, *b)),
            _ => None,
        })
        .flatten()
        .collect();
    // The errors of the rules of A to F: apart from the diagnostics.
    let mut z1: Vec<Diagnostic> = checks::task_konts(&built.program, &built.tys, &comps);
    z1.extend(checks::own_op_escapes(&built.program, &built.tys, &comps));
    z1.extend(checks::local_escapes(&built.program, &built.tys, &comps));
    z1.extend(checks::twice_resumed(&built.program));
    for (i, ds) in each.body_diags {
        if !reach.contains(&i) {
            diags.extend(ds);
        }
    }
    for (i, ds) in each.body_z1 {
        if !reach.contains(&i) {
            z1.extend(ds);
        }
    }
    // The errors that the analysis of a body that it does not support found
    // before it stopped: they hold if no callee of the body reaches such a
    // body (so no summary of the worst case gave them).
    for (i, ds) in each.later {
        let clean = callees
            .get(i)
            .is_none_or(|c| c.iter().all(|j| !reach.contains(j)));
        if clean {
            z1.extend(ds);
        }
    }
    let _ = crate::analysis::clause::take_z1_sink();
    let effects: Vec<(crate::FnId, crate::program::EffectSig)> = effects
        .into_inner()
        .into_iter()
        .filter(|(f, _)| {
            a.decls
                .iter()
                .position(|d| d.func == Some(*f))
                .is_none_or(|i| !reach.contains(&i))
        })
        .collect();
    let cells = (
        std::cell::RefCell::new(Vec::new()),
        std::cell::RefCell::new(effects),
        std::cell::RefCell::new(Some(Vec::new())),
    );
    let mut out = finish(a, built, facts, (Vec::new(), Vec::new()), cells, no_runtime);
    out.diags = diags;
    out.z1 = z1;
    // A function whose body stops, or reaches such a body, has no signature
    // from its body: the worst case of its declaration, and `weft-gate
    // sigdiff` does not compare it ([`IrFacts::no_ir`]).
    for &i in &reach {
        let Some(f) = a.decls.get(i).and_then(|d| d.func) else {
            continue;
        };
        if let Some(sig) = out.sigs.get_mut(f.index()) {
            worst_case(a, built, f, sig);
        }
        if !out.no_ir.contains(&f) {
            out.no_ir.push(f);
        }
    }
    s.fallback = Some(why.clone());
    s.pending = Some(Pending {
        reason: why,
        copy: None,
        rule_g: true,
        weak: None,
        markers_only: false,
        part: None,
        copy_part: None,
    });
    (s, Some(out))
}

/// The bodies that reach a body of `failed` (indices of
/// [`Analysis::bodies`]), with the bodies of `failed`: a body reaches a body
/// if a body of its component calls it, names its function as a value, or
/// runs it as an `on abort` function, also through other bodies. The second
/// result is the bodies that each body names so (its callees).
fn reaching(
    a: &Analysis,
    built: &Built,
    failed: &std::collections::BTreeSet<usize>,
) -> (
    std::collections::BTreeSet<usize>,
    Vec<std::collections::BTreeSet<usize>>,
) {
    use weft_ir::{Callee, Const, Operand, StmtKind, TermKind, UnwindAction};
    let index_of: std::collections::HashMap<weft_ir::FnId, usize> = built
        .fns
        .iter()
        .filter_map(|(sema, f)| {
            a.decls
                .iter()
                .position(|d| d.func == Some(*sema))
                .map(|i| (*f, i))
        })
        .collect();
    let mut callees: Vec<std::collections::BTreeSet<usize>> =
        vec![std::collections::BTreeSet::new(); built.entries.len()];
    for (i, e) in built.entries.iter().enumerate() {
        let Outcome::Built(entry) = e.outcome else {
            continue;
        };
        let Some(set) = callees.get_mut(i) else {
            continue;
        };
        let note = |set: &mut std::collections::BTreeSet<usize>, op: &Operand| {
            if let Operand::Const(Const::Fn(g, _)) = op {
                if let Some(&j) = index_of.get(g) {
                    set.insert(j);
                }
            }
        };
        for b in component(built, entry) {
            let Some(body) = built.program.bodies.get(b.index()) else {
                continue;
            };
            for blk in &body.blocks {
                for st in &blk.stmts {
                    match &st.kind {
                        StmtKind::UnwindValue(_, UnwindAction::OnAbort(g)) => {
                            if let Some(&j) = index_of.get(g) {
                                set.insert(j);
                            }
                        }
                        StmtKind::Assign(_, rv) => {
                            for op in crate::analysis::transfer::rvalue_operands(rv) {
                                note(set, op);
                            }
                        }
                        _ => {}
                    }
                }
                if let TermKind::Call { callee, args, .. } = &blk.term.kind {
                    match callee {
                        Callee::Fn(g, _) => {
                            if let Some(&j) = index_of.get(g) {
                                set.insert(j);
                            }
                        }
                        Callee::Value(op) => note(set, op),
                    }
                    for op in args {
                        note(set, op);
                    }
                }
                // The operands of the other terminators (a spawn, a fork, a
                // perform, a resume) can name a function item as a value.
                for op in term_operands(&blk.term.kind) {
                    note(set, op);
                }
            }
        }
    }
    let mut reach = failed.clone();
    loop {
        let more: Vec<usize> = callees
            .iter()
            .enumerate()
            .filter(|(i, c)| !reach.contains(i) && c.iter().any(|j| reach.contains(j)))
            .map(|(i, _)| i)
            .collect();
        if more.is_empty() {
            return (reach, callees);
        }
        reach.extend(more);
    }
}

/// The operands of a terminator that is not a call.
pub(crate) fn term_operands(t: &weft_ir::TermKind) -> Vec<&weft_ir::Operand> {
    use weft_ir::TermKind;
    match t {
        TermKind::Spawn { task, .. } => vec![task],
        TermKind::Fork { branches, .. } => branches.iter().collect(),
        TermKind::Perform { args, .. } => args.iter().collect(),
        TermKind::Resume { arg, .. } => vec![arg],
        _ => Vec::new(),
    }
}

/// Each reason of the fallback of a program, not only the first (plan stage
/// R0z, Z0: `weft check --reasons`). The groups `on` are on.
///
/// The list has: each body that the builder does not lower, the groups that
/// are off, each body with no IR and no error; else each body that the fact
/// generator does not support (the fact generator goes on after it, as
/// [`emit_each`] does), each construct with no full facts (stage R0g), and
/// the same for the copies of the callees (stage R0k-a) if the first reason
/// asks for them.
pub fn reasons(a: &Analysis, on: Groups, no_runtime: bool) -> Vec<String> {
    let built = site_view(a, irbuild::build(a));
    let mut out = Vec::new();
    let name = |i: usize| a.decls.get(i).map_or_else(String::new, |d| d.name.clone());
    for e in &built.entries {
        if let Outcome::Unsupported(u) = &e.outcome {
            out.push(format!(
                "the builder does not lower `{}`: {}",
                e.name,
                u.construct.name()
            ));
        }
    }
    let bodies = scope::groups(&built);
    let used = bodies.iter().fold(Groups::NONE, |g, b| g.union(*b));
    let off = used.minus(on);
    if !off.is_empty() {
        out.push(off_text(off));
    }
    for e in &built.entries {
        if let (Outcome::NoIr(n), false) = (&e.outcome, e.reported) {
            out.push(format!(
                "`{}` has no IR ({}), and the program reports no error for it",
                e.name,
                n.reason()
            ));
        }
    }
    if !out.is_empty() {
        return out;
    }
    let s = Scope {
        bodies,
        used,
        fallback: None,
        pending: None,
    };
    // `first`: the program of the builder (R-SELF-ALONE of plan stage R0z
    // C10, `clause::alone`); else the copies, with the notes of main.
    let each = |b: &Built, weak: bool, first: bool| {
        let _ = crate::analysis::clause::take_pending();
        let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
        let (d, e, o) = (
            std::cell::RefCell::new(Vec::new()),
            std::cell::RefCell::new(Vec::new()),
            std::cell::RefCell::new(None),
        );
        let input = Input {
            analysis: a,
            built: b,
            scope: &s,
            diags: &d,
            effects: &e,
            no_runtime,
            on_abort: &o,
        };
        let _weak = weak.then(crate::analysis::transfer::WeakRowOps::enter);
        let r = emit_each(&input, &mut facts, false);
        let raw = crate::analysis::clause::take_pending_raw();
        let list = if first && r.failed.is_empty() {
            crate::analysis::clause::alone(raw)
        } else {
            crate::analysis::clause::main_list(raw)
        };
        let mut pend: Vec<String> = list.iter().map(ToString::to_string).collect();
        pend.sort();
        pend.dedup();
        (r.failed, pend)
    };
    let (failed, pend) = each(&built, false, true);
    for (i, u) in &failed {
        out.push(format!("`{}`: {u}", name(*i)));
    }
    for u in &pend {
        out.push(format!("pending: {u}"));
    }
    // The copies of plan stage R0z Z3, part f: a program whose only reason
    // is a perform whose rest of the handled body the facts do not find.
    let rest = failed.is_empty() && !pend.is_empty() && pend.iter().all(|x| copy_reasons(x));
    let first = failed.first().map(|(_, u)| instantiate::wanted(u));
    if first == Some(true) || rest {
        {
            match instantiate::instantiate(&built) {
                None => {
                    out.push("with the copies of the callees: no copy".to_string());
                    // The part view (plan stage R0z Z6 Part C), as `run`
                    // takes it.
                    if first == Some(true) {
                        out.extend(part_reasons(&built, &each, &name));
                    }
                }
                Some(inst) => {
                    let (f2, p2) = each(&inst.built, inst.weak_ok, false);
                    for (i, u) in &f2 {
                        out.push(format!(
                            "with the copies of the callees: `{}`: {u}",
                            name(*i)
                        ));
                    }
                    for u in &p2 {
                        out.push(format!("with the copies of the callees: pending: {u}"));
                    }
                    // The part view (plan stage R0z Z6 Part C), as `run`
                    // takes it: the view of the closure runs comes after it.
                    let full = f2.is_empty() && p2.is_empty();
                    let part = if !full && first == Some(true) {
                        part_reasons(&built, &each, &name)
                    } else {
                        Vec::new()
                    };
                    let part_full = part.last().is_some_and(|x| x.ends_with(": no reason"));
                    out.extend(part);
                    if full {
                        out.push("with the copies of the callees: no reason".to_string());
                    } else if first == Some(true) && !part_full {
                        // The view of the copies of the closure runs (plan
                        // stage R0z C16), as `run` takes it.
                        if let Some(w) = weak_inst(&built) {
                            let (f3, p3) = each(&w.built, w.weak_ok, false);
                            for (i, u) in &f3 {
                                out.push(format!("{WEAK_RUNS}: `{}`: {u}", name(*i)));
                            }
                            for u in &p3 {
                                out.push(format!("{WEAK_RUNS}: pending: {u}"));
                            }
                            if f3.is_empty() && p3.is_empty() {
                                out.push(format!("{WEAK_RUNS}: no reason"));
                            }
                        }
                    }
                }
            }
        }
    }
    let _ = crate::analysis::clause::take_z1_sink();
    let _ = crate::analysis::clause::take_pending();
    out
}

/// The reasons of one view: the bodies with no full facts, and the pending
/// reasons.
type ViewReasons = (Vec<(usize, Unsupported)>, Vec<String>);

/// The lines of [`reasons`] for the part view of plan stage R0z Z6 Part C
/// ([`instantiate::instantiate_part`], [`part_view`]), with the reasons of
/// `each` on its program; none if the view has no program. The last line
/// ends with `: no reason` if the facts of the view are full.
fn part_reasons(
    built: &Built,
    each: &dyn Fn(&Built, bool, bool) -> ViewReasons,
    name: &dyn Fn(usize) -> String,
) -> Vec<String> {
    let Some(p) = instantiate::instantiate_part(built) else {
        return Vec::new();
    };
    let (f, pend) = each(&p.built, p.weak_ok, false);
    let mut out: Vec<String> = f
        .iter()
        .map(|(i, u)| format!("{PART_VIEW}: `{}`: {u}", name(*i)))
        .collect();
    out.extend(pend.iter().map(|u| format!("{PART_VIEW}: pending: {u}")));
    if out.is_empty() {
        out.push(format!("{PART_VIEW}: no reason"));
    }
    out
}

/// The start of each line of [`reasons`] for the part view of the copies
/// (plan stage R0z Z6 Part C, `part_view`).
pub const PART_VIEW: &str = "with the copies of the callees and the dispatch of a field value";

/// The start of each line of [`reasons`] for the view of the copies of the
/// closure runs (plan stage R0z C16).
pub const WEAK_RUNS: &str = "with the copies of the closure runs";

/// True if the pending reason `why` (its text, or the text of its
/// [`Unsupported`]) can go with the call-site copies of stage R0k-a
/// ([`rest_view`]): a perform whose rest of the handled body the facts do
/// not find (plan stage R0z Z3, part f), a task that runs code of a caller,
/// or a clause with a resume point in a scope body whose region has a node
/// that runs the clause and code after the perform (plan stage R0z Z5).
/// With the copies, the code of a callee that performs the operation of a
/// local handler is code of the site: its perform is a node of the handled
/// body, and a task of the clause runs a known closure. The copies apply
/// only if their facts are full.
fn copy_reasons(why: &str) -> bool {
    why.ends_with(handlers::REST_NOT_FOUND)
        || why.ends_with(templates::TASK_CODE)
        || why.ends_with(handlers::SCOPE_RESUME_AGAIN)
}

/// True if the program of `a` is a binary whose `main` the runtime starts:
/// a body that the runtime starts is a function, not a test, and it is not
/// in a library (plan stage R0z Z4, R-SITE of the kont regions).
fn binary_main(a: &Analysis) -> bool {
    a.decls
        .iter()
        .any(|d| d.started && !d.library && d.func.is_some())
}

/// The facts of the program `built` with the copies of stage R0k-c1
/// (`instantiate::instantiate_kont`), and true if they have no construct
/// with no full facts ([`Pending::copy`]). False if the copies leave a
/// `resume` of a captured continuation ([`Pending::copy_part`]).
///
/// `None` if the program gets no copy, if the emit fails, or if a note of
/// another reason is left.
fn kont_view(
    a: &Analysis,
    built: &Built,
    s: &Scope,
    no_runtime: bool,
    kept: Vec<Diagnostic>,
) -> Option<(Box<IrFacts>, bool)> {
    let inst = instantiate::instantiate_kont_for(built, binary_main(a))?;
    let covered: std::collections::BTreeSet<weft_ir::BodyId> = inst
        .covered
        .iter()
        .filter_map(|c| inst.built.program.closures.get(c.index()).map(|d| d.body))
        .collect();
    if covered.is_empty() && inst.built.program.resume_handles.is_empty() {
        return None;
    }
    let _ = crate::analysis::clause::take_pending();
    let _weak = inst
        .weak_ok
        .then(crate::analysis::transfer::WeakRowOps::enter);
    let _covered = crate::analysis::clause::KontCovered::enter(covered);
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let emitted = std::cell::RefCell::new(Vec::new());
    let effects = std::cell::RefCell::new(Vec::new());
    let on_abort = std::cell::RefCell::new(None);
    let second = {
        let input = Input {
            analysis: a,
            built: &inst.built,
            scope: s,
            diags: &emitted,
            effects: &effects,
            no_runtime,
            on_abort: &on_abort,
        };
        emit(&input, &mut facts)
    };
    let left = crate::analysis::clause::take_pending();
    let kont_only = left
        .iter()
        .all(|x| x.reason == crate::analysis::clause::KONT_CAPTURED);
    if second.is_err() || !kont_only {
        let _ = crate::analysis::clause::take_z1_sink();
        return None;
    }
    // The check uses no error of Z1 with these facts: with full facts the
    // program is in scope without Z1, and with a note left only an error of
    // the facts rejects it.
    let z1 = crate::analysis::clause::take_z1_sink();
    let out = finish(
        a,
        &inst.built,
        facts,
        (kept, z1),
        (emitted, effects, on_abort),
        no_runtime,
    );
    let _ = crate::analysis::clause::take_pending();
    Some((Box::new(out), left.is_empty()))
}

/// The facts of the program `built` with the copies of stage R0k-a
/// (`instantiate::instantiate`), if they have no construct with no full
/// facts ([`Pending::copy`]): plan stage R0z Z3, part f. The program has
/// only the pending reason [`handlers::REST_NOT_FOUND`]: a closure body runs
/// at a node that is not in the handled body of its perform (a clause that
/// runs its parameter). A copy region of the closure body at that run puts
/// the perform there. From plan stage R0z Z5 the reason can also be
/// `templates::TASK_CODE` ([`copy_reasons`]): a clause that runs a function
/// value of a callee as a task gets the closure of the copy of the callee.
fn rest_view(
    a: &Analysis,
    built: &Built,
    s: &Scope,
    no_runtime: bool,
    kept: Vec<Diagnostic>,
) -> Option<Box<IrFacts>> {
    let inst = instantiate::instantiate(built)?;
    let _ = crate::analysis::clause::take_pending();
    let _weak = inst
        .weak_ok
        .then(crate::analysis::transfer::WeakRowOps::enter);
    let mut facts: Vec<FnFacts> = a.decls.iter().map(seed).collect();
    let emitted = std::cell::RefCell::new(Vec::new());
    let effects = std::cell::RefCell::new(Vec::new());
    let on_abort = std::cell::RefCell::new(None);
    let second = {
        let input = Input {
            analysis: a,
            built: &inst.built,
            scope: s,
            diags: &emitted,
            effects: &effects,
            no_runtime,
            on_abort: &on_abort,
        };
        emit(&input, &mut facts)
    };
    let left = crate::analysis::clause::take_pending();
    if second.is_err() || !left.is_empty() {
        let _ = crate::analysis::clause::take_z1_sink();
        return None;
    }
    // The copies give the program full facts: the check uses no error of Z1
    // there (the program is in scope without Z1).
    let z1 = crate::analysis::clause::take_z1_sink();
    let out = finish(
        a,
        &inst.built,
        facts,
        (kept, z1),
        (emitted, effects, on_abort),
        no_runtime,
    );
    let _ = crate::analysis::clause::take_pending();
    Some(Box::new(out))
}

/// The cells of one emit: its diagnostics, its effects, and its `W0118` rows.
type EmitCells = (
    std::cell::RefCell<Vec<Diagnostic>>,
    std::cell::RefCell<Vec<(crate::FnId, crate::program::EffectSig)>>,
    std::cell::RefCell<Option<Vec<Diagnostic>>>,
);

/// The result of [`run`] from the facts `facts` of an emit of program
/// `built`: the pruned rows, the signatures and the diagnostics.
fn finish(
    a: &Analysis,
    built: &Built,
    mut facts: Vec<FnFacts>,
    (kept, mut z1): (Vec<Diagnostic>, Vec<Diagnostic>),
    (emitted, effects, on_abort): EmitCells,
    no_runtime: bool,
) -> IrFacts {
    // The rows that no rule reads go (stage C1.4).
    for f in &mut facts {
        prune::prune(f);
    }
    // An emit that gives no W0118 (a test hook): the summaries give it.
    let on_abort = on_abort.into_inner().unwrap_or_else(|| {
        let sums = summaries(a, built);
        checks::on_abort_rows(a, built, &sums, no_runtime)
    });
    let (sigs, no_ir) = ir_sigs(a, built, effects.into_inner());
    let bodies = a
        .decls
        .iter()
        .zip(facts)
        .map(|(b, facts)| BodyFacts {
            func: b.func,
            unit: b.unit,
            facts,
            // A test has no signature and no summary: its row is empty.
            effects: b
                .func
                .and_then(|f| sigs.get(f.index()))
                .map(|s| s.effects.clone())
                .unwrap_or_default(),
        })
        .collect();
    let mut diags = kept;
    diags.extend(on_abort);
    // The `fip` functions with the signatures of the `ir` pipeline. A body
    // with no IR has no inferred row: W1004 takes its declaration, not the
    // worst case, which would add an error of the worst case to the type
    // error of the body (`49_fip_paths.wf`, `unknown`).
    let fns: Vec<crate::FnId> = a
        .decls
        .iter()
        .filter_map(|b| b.func)
        .filter(|f| a.program.fns.get(f.index()).is_some_and(|d| d.decl.is_fip))
        .collect();
    if !fns.is_empty() {
        let mut fip_sigs = sigs.clone();
        for &f in &no_ir {
            if let (Some(s), Some(def)) =
                (fip_sigs.get_mut(f.index()), a.program.fns.get(f.index()))
            {
                s.clone_from(&def.sig);
            }
        }
        diags.extend(crate::fip_diags(&a.program, &fip_sigs, &fns));
    }
    diags.extend(built.diags.iter().cloned());
    diags.extend(emitted.into_inner());
    if crate::analysis::clause::z1_on() {
        z1.extend(checks::twice_resumed(&built.program));
    }
    IrFacts {
        bodies,
        diags,
        sigs,
        no_ir,
        z1,
    }
}

/// The bodies of the component of the function or test body `entry`.
///
/// They are in the order of their ids (`docs/ir.md` 6.1): the body and each
/// body inside it (closures, clauses, handled bodies, scope bodies). They share
/// the tables of one `FnFacts`.
pub fn component(built: &Built, entry: weft_ir::BodyId) -> Vec<weft_ir::BodyId> {
    let Some(e) = built
        .entries
        .iter()
        .position(|x| x.outcome == Outcome::Built(entry))
    else {
        return Vec::new();
    };
    scope::body_entries(built)
        .into_iter()
        .enumerate()
        .filter(|(_, x)| *x == Some(e))
        .map(|(i, _)| weft_ir::BodyId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect()
}

/// A closure that captures a value that is not `many` (a `@ uniq`
/// reference, a value that is not `many` itself) is not `many`, and so is
/// each variable of a local that can hold it (`Lower::closure_not_many`;
/// W0503: a `multi` resume would copy it). The analysis gives the `@ uniq`
/// mode of a variable (`templates::Em::meet_uniq`), so this pass runs on the
/// facts, over the join of the states of each body (`unions`), and not in
/// the builder (plan stage R0i-b: before, the value flow of the old
/// lowering gave it in `thir::Binding::value`).
fn not_many(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    unions: &std::collections::HashMap<weft_ir::BodyId, crate::analysis::State>,
    vars: &vars::Vars,
    facts: &mut FnFacts,
) {
    let var_of = |b: weft_ir::BodyId, l: weft_ir::LocalId| {
        vars.get(&vars::VarKey::S(b, l))
            .or_else(|| vars.get(&vars::VarKey::C(b, l)))
    };
    let once = |facts: &FnFacts, v: weft_facts::VarId| {
        facts.vars.get(v.index()).is_some_and(|x| x.flags.once)
    };
    for _ in 0..=facts.vars.len() {
        let mut grew = false;
        let not_many_closure = |facts: &FnFacts, c: weft_ir::ClosureId| {
            p.closures.get(c.index()).is_some_and(|d| {
                d.captures
                    .iter()
                    .filter_map(|cap| var_of(d.maker, cap.source.local))
                    .any(|v| once(facts, v))
            })
        };
        for (&b, st) in unions {
            let Some(body) = p.body(b) else {
                continue;
            };
            for (j, d) in body.locals.iter().enumerate() {
                // Only a local of a type with a function part, as the old
                // lowering marks it (`Builder::binding_props_of`).
                if !tys.mentions_fn(d.ty) {
                    continue;
                }
                let l = weft_ir::LocalId(u32::try_from(j).unwrap_or(u32::MAX));
                let Some(v) = var_of(b, l) else {
                    continue;
                };
                if once(facts, v) {
                    continue;
                }
                let holds = st.value((b, l), &[]).flat().fns.iter().any(|f| match f {
                    crate::analysis::FnVal::Closure(c) | crate::analysis::FnVal::Made(c, _) => {
                        not_many_closure(facts, *c)
                    }
                    _ => false,
                });
                if holds {
                    if let Some(x) = facts.vars.get_mut(v.index()) {
                        x.flags.once = true;
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
}

/// The facts of the declaration `d` of a body: the name and the flags of
/// the driver (`library()`, `started()`, `no_runtime()`). They do not depend
/// on the code of the body, and they do not come from the old lowering
/// (plan stage R0i). The names of the effects come from the facts of the IR
/// ([`decls::effect_names`]).
pub(crate) fn seed(d: &crate::BodyDecl) -> FnFacts {
    FnFacts {
        name: d.name.clone(),
        library: d.library,
        started: d.started,
        no_runtime: d.no_runtime,
        ..FnFacts::default()
    }
}

/// The signatures of the `ir` pipeline, by [`crate::FnId`] (plan stage
/// R0i): the declaration of each function, with the row `effects` of each
/// function whose summary comes from its body.
///
/// A function of the program whose body has no IR (a type error, W0303)
/// gets the row of the worst case of its declaration
/// (`crate::analysis::sig::from_declaration`: the summary that its callers
/// apply); a stated row stays, with the other parts of the worst case, as
/// for a function whose summary comes from its body. So the authority of a
/// dependency (`weft deps`, W0901) does not get weaker for such a body (R0i
/// fix). The program has an error for the body (`irbuild::Entry::reported`).
/// An extern function and a function of the prelude keep their
/// declaration. The second result holds the functions whose body has no
/// IR.
pub fn ir_sigs(
    a: &Analysis,
    built: &Built,
    effects: Vec<(crate::FnId, crate::program::EffectSig)>,
) -> (Vec<crate::FnSig>, Vec<crate::FnId>) {
    let prog = &a.program;
    let mut sigs: Vec<crate::FnSig> = prog.fns.iter().map(|f| f.sig.clone()).collect();
    let no_ir: Vec<crate::FnId> = a
        .decls
        .iter()
        .zip(&built.entries)
        .filter(|(_, e)| matches!(e.outcome, Outcome::NoIr(_)))
        .filter_map(|(b, _)| b.func)
        .collect();
    for &f in &no_ir {
        if let Some(sig) = sigs.get_mut(f.index()) {
            worst_case(a, built, f, sig);
        }
    }
    for (f, e) in effects {
        if let Some(sig) = sigs.get_mut(f.index()) {
            sig.effects = e;
        }
    }
    (sigs, no_ir)
}

/// Gives the signature `sig` of function `f` the row of the worst case of
/// its declaration ([`ir_sigs`]); a stated row stays, with the other parts
/// of the worst case.
fn worst_case(a: &Analysis, built: &Built, f: crate::FnId, sig: &mut crate::FnSig) {
    let prog = &a.program;
    let Some(decl) = built
        .fns
        .get(&f)
        .and_then(|g| built.program.fns.get(g.index()))
    else {
        return;
    };
    let Ok(sum) = crate::analysis::sig::from_declaration(prog, f, decl, &built.tys) else {
        return;
    };
    let worst = crate::analysis::sig::to_effect_sig(prog, &sum);
    sig.effects = if sig.declared {
        crate::program::EffectSig {
            muts: sig.effects.muts.clone(),
            named: sig.effects.named.clone(),
            passthrough: sig.effects.passthrough.clone(),
            raises: worst.raises,
            multi: worst.multi,
            drops: worst.drops,
            holds: worst.holds,
            pins: worst.pins,
            task_effects: worst.task_effects,
            ..crate::program::EffectSig::default()
        }
    } else {
        worst
    };
}

/// The body and the block of each node of `hx.perform_counts`, with its
/// counts (`Handlers::perform_counts`). A node that `table` does not have is
/// not there.
///
/// A node that runs a clause which performs the effect is not there too: the
/// counts are only of the callee, and `escapes_at` at the node is also of the
/// clause. `handle M { fn m(k) { m(1); m(1); resume(1) } } in { f() }`
/// performs `M` two times, and `f` performs it one time (hole hunt round 19).
fn perform_sites(
    hx: &crate::analysis::clause::Handlers,
    facts: &weft_facts::FnFacts,
    table: &nodes::NodeTable,
) -> crate::analysis::summarize::PerformSites {
    let keys: std::collections::HashMap<weft_facts::NodeId, nodes::NodeKey> =
        table.iter().map(|(k, n)| (*n, *k)).collect();
    let mut in_clauses: std::collections::BTreeMap<weft_facts::HandlerId, Vec<&String>> =
        std::collections::BTreeMap::new();
    for (h, e) in &facts.clause_performs {
        in_clauses.entry(*h).or_default().push(e);
    }
    let of_clauses: std::collections::BTreeSet<(weft_facts::NodeId, &String)> = hx
        .runs
        .iter()
        .filter_map(|r| Some((r.node, in_clauses.get(&hx.ids.get(&r.handler)?.0)?)))
        .flat_map(|(n, es)| es.iter().map(move |e| (n, *e)))
        .collect();
    hx.perform_counts
        .iter()
        .filter(|((n, e), _)| !of_clauses.contains(&(*n, e)))
        .filter_map(|((n, e), c)| {
            keys.get(n)
                .map(|k| ((*n, e.clone()), (k.body, k.block, c.clone())))
        })
        .collect()
}

#[cfg(test)]
mod kept_tests {
    #![allow(clippy::unwrap_used)]
    use super::{live_points, only_run_lends, self_kept};
    use crate::analysis::summary::Clash;
    use std::collections::BTreeSet;
    use weft_facts::{FnFacts, NodeId, RootKind, VarId};

    /// The facts of `let a = &w[0]; <n2: change>; print(a)` with the nodes
    /// n0 -> n1 -> n2 -> n3 and `a` = v0.
    fn facts() -> (FnFacts, weft_facts::PlaceId) {
        let mut f = FnFacts::default();
        let w = f.add_root("w", RootKind::Local);
        f.cfg_edge = vec![
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(3)),
        ];
        f.points_into.push((VarId(0), w));
        f.rebound_at.push((VarId(0), NodeId(1)));
        f.uses.push((VarId(0), NodeId(3)));
        f.mutates_at.push((NodeId(2), w));
        (f, w)
    }

    /// A reference that is used after a node is live after it; before its
    /// binding, and at the node that binds it, it is not.
    #[test]
    fn a_reference_is_live_between_its_binding_and_its_use() {
        let (f, w) = facts();
        let at: BTreeSet<NodeId> = [NodeId(0), NodeId(1), NodeId(2), NodeId(3)].into();
        let live = live_points(&f, &at);
        assert!(live.get(&NodeId(2)).is_some_and(|s| s.contains(&w)));
        assert!(!live.contains_key(&NodeId(1)));
        assert!(!live.contains_key(&NodeId(0)));
        assert!(!live.contains_key(&NodeId(3)));
    }

    /// Each change gets a pair with each place that a live reference points
    /// into (`Summary::self_kept`).
    #[test]
    fn a_change_pairs_with_the_live_references() {
        let (f, w) = facts();
        assert_eq!(self_kept(&f, &BTreeSet::new()), vec![(w, w, Clash::Ref)]);
    }

    /// A lend of a run of a value of a caller gives no pair. A lend that the
    /// body makes at the same node too gives one.
    #[test]
    fn a_lend_of_a_run_gives_no_pair() {
        let (mut f, w) = facts();
        let lend = (NodeId(2), w);
        f.mutates_at.clear();
        f.lends_mut.push(lend);
        let runs = only_run_lends(&f, &[lend]);
        assert!(runs.contains(&lend));
        assert_eq!(self_kept(&f, &runs), vec![]);
        f.lends_mut.push(lend);
        let runs = only_run_lends(&f, &[lend]);
        assert!(runs.is_empty());
        assert_eq!(self_kept(&f, &runs), vec![(w, w, Clash::Ref)]);
    }
}

#[cfg(test)]
mod tests {
    use super::broken_ir;
    use weft_ir::verify::{Broken, Rule};
    use weft_ir::BodyId;

    #[test]
    fn an_ir_that_breaks_a_rule_is_refused() {
        assert_eq!(broken_ir(&[]), None);
        let b = Broken {
            rule: Rule::UnwindOrder,
            body: BodyId(3),
            block: None,
            local: None,
        };
        let why = broken_ir(&[b]).unwrap_or_default();
        assert!(why.contains("V16: body b3"), "{why}");
    }
}
