//! B6: proofs that link the verified exec core to the proof models.
//! See `README.md` for the theorems and the limits.
//!
//! The crate includes the source files of the three developments with
//! `#[path]`. It does not copy them. Thus each proof here is about the exact
//! code and the exact model definitions. A change to an included file can
//! break this crate. Then the link is broken, and `cargo xtask verify-crate link`
//! fails.
//! `cargo xtask check-copies` checks that this file includes the expected files, that
//! each included file is a module of its home crate, and that this crate has
//! no copy of an included item. `cargo xtask verify-crate link` runs it first.

// The verified exec core: the code that the checker and the interpreter run.
// Source: crates/weft-verified/src/.
#[path = "../../../crates/weft-verified/src/places.rs"]
pub mod places;
#[path = "../../../crates/weft-verified/src/dataflow.rs"]
pub mod dataflow;
#[path = "../../../crates/weft-verified/src/lifecycle.rs"]
pub mod lifecycle;
#[path = "../../../crates/weft-verified/src/tasks.rs"]
pub mod slot_tasks;
#[path = "../../../crates/weft-verified/src/task_conflict.rs"]
pub mod task_conflict;
#[path = "../../../crates/weft-verified/src/window.rs"]
pub mod window;
#[path = "../../../crates/weft-verified/src/factgen.rs"]
pub mod factgen;
#[path = "../../../crates/weft-verified/src/ir_wf.rs"]
pub mod ir_wf;
#[path = "../../../crates/weft-verified/src/ir_cells.rs"]
pub mod ir_cells;
#[path = "../../../crates/weft-verified/src/ir_temps.rs"]
pub mod ir_temps;
#[path = "../../../crates/weft-verified/src/ir_embed.rs"]
pub mod ir_embed;
#[path = "../../../crates/weft-verified/src/ir_rc.rs"]
pub mod ir_rc;
#[path = "../../../crates/weft-verified/src/ir_refine.rs"]
pub mod ir_refine;
#[path = "../../../crates/weft-verified/src/ir_held.rs"]
pub mod ir_held;
#[path = "../../../crates/weft-verified/src/ir_stores.rs"]
pub mod ir_stores;
#[path = "../../../crates/weft-verified/src/flows.rs"]
pub mod flows;
#[path = "../../../crates/weft-verified/src/flows_linear.rs"]
pub mod flows_linear;
#[path = "../../../crates/weft-verified/src/flows_multi.rs"]
pub mod flows_multi;
#[path = "../../../crates/weft-verified/src/flows_moves.rs"]
pub mod flows_moves;
#[path = "../../../crates/weft-verified/src/w0301.rs"]
pub mod w0301;
#[path = "../../../crates/weft-verified/src/w0301_search.rs"]
pub mod w0301_search;
#[path = "../../../crates/weft-verified/src/glue.rs"]
pub mod glue;
#[path = "../../../crates/weft-verified/src/copies.rs"]
pub mod copies;
#[path = "../../../crates/weft-verified/src/cert.rs"]
pub mod cert;
#[path = "../../../crates/weft-verified/src/eff_embed.rs"]
pub mod eff_embed;
#[path = "../../../crates/weft-verified/src/eff_refine.rs"]
pub mod eff_refine;
#[path = "../../../crates/weft-verified/src/eff_rows.rs"]
pub mod eff_rows;
#[path = "../../../crates/weft-verified/src/eff_sites.rs"]
pub mod eff_sites;
#[path = "../../../crates/weft-verified/src/eff_escape.rs"]
pub mod eff_escape;
#[path = "../../../crates/weft-verified/src/eff_names.rs"]
pub mod eff_names;
#[path = "../../../crates/weft-verified/src/ids.rs"]
pub mod ids;
#[path = "../../../crates/weft-verified/src/tables.rs"]
pub mod tables;
#[path = "../../../crates/weft-verified/src/verdict.rs"]
pub mod verdict;
#[path = "../../../crates/weft-verified/src/pair_index.rs"]
pub mod pair_index;
#[path = "../../../crates/weft-verified/src/sorted.rs"]
pub mod sorted;
#[path = "../../../crates/weft-verified/src/input_facts.rs"]
pub mod input_facts;
#[path = "../../../crates/weft-verified/src/sig_rules.rs"]
pub mod sig_rules;
#[path = "../../../crates/weft-verified/src/task_modes.rs"]
pub mod task_modes;
#[path = "../../../crates/weft-verified/src/summary_check.rs"]
pub mod summary_check;
#[path = "../../../crates/weft-verified/src/kont_late.rs"]
pub mod kont_late;

// The group-borrowing model: the base model, its soundness, B1 (CFG), B3
// (layout, its soundness proof and its examples) and B4 (tasks). Source:
// proofs/borrowing/src/. The names stay the same, because the files refer to
// `crate::model`, `crate::soundness`, `crate::cfg`, `crate::layout`,
// `crate::layout_proof` and `crate::tasks`. The exec module `tasks.rs` of the
// core has the name `slot_tasks` here, because no other file refers to it.
#[path = "../../borrowing/src/model.rs"]
pub mod model;
#[path = "../../borrowing/src/soundness.rs"]
pub mod soundness;
#[path = "../../borrowing/src/cfg.rs"]
pub mod cfg;
#[path = "../../borrowing/src/multi.rs"]
pub mod multi;
#[path = "../../borrowing/src/rc.rs"]
pub mod rc;
#[path = "../../borrowing/src/layout.rs"]
pub mod layout;
#[path = "../../borrowing/src/layout_proof.rs"]
pub mod layout_proof;
#[path = "../../borrowing/src/layout_examples.rs"]
pub mod layout_examples;
#[path = "../../borrowing/src/tasks.rs"]
pub mod tasks;
#[path = "../../borrowing/src/tasks_cfg.rs"]
pub mod tasks_cfg;
#[path = "../../borrowing/src/modular.rs"]
pub mod modular;

// The effects development: the model, the checker and the theorems E1 to E5.
// Source: proofs/effects/src/. The includes are in src/effects/mod.rs.
pub mod effects;

/// L1: rule 3 and the B3 kill predicate.
pub mod places_link;
/// L1b: footprints, `within` and `overlaps`.
pub mod footprint_link;
/// L2: `propagate` and the B1 CFG checker.
pub mod dataflow_link;
/// L2-clo: `propagate` and the B1 CFG checker with closure values.
pub mod clo_link;
/// L2-multi: `propagate` and the B1m checker (a set of groups for each reference).
pub mod multi_link;
/// L2-IR: the embedding of the reference facts of an IR body.
pub mod embed_link;
/// L2-rc: borrows through `Rc` handles in the borrowing mirror (B1rc).
pub mod rc_link;
/// L2-glue: the translation validation of the borrowing mirror.
pub mod refine_link;
/// L2-held: the held reference of each load is the value of its slot.
pub mod held_link;
pub mod stores_link;
/// L2-homes: the homes are the owner roots of the facts (T5).
pub mod homes_link;
/// L2-K: the verified fact kernel at a B1 call.
pub mod factgen_link;
/// L2-gen: the verified W0301 gen sets and the B1 facts.
pub mod w0301_link;
/// L3: the lifecycle state machines and the effects machine.
pub mod lifecycle_link;
/// L-glue-in: the checks of the gen sets, the cover and the prune step.
pub mod glue_link;
pub mod copies_link;
/// L-cert: the composition of the certificates (T12).
pub mod cert_link;
pub mod search_link;
/// L-rows: the row form of the typed facts, the typed errors and the cover of the verdict.
pub mod tables_link;
/// L-vrules: the rules of signatures, calls and tasks, on the facts and in the model.
pub mod vrules_link;
pub mod names_link;
/// L-input: the input facts of the places are the inputs of the verified rules.
pub mod input_link;
/// L4: the mirror of the effects fragment and the checker of the effects model.
pub mod eff_link;
/// L4: the vacuity guards of the mirror of the effects fragment.
pub mod eff_examples;
/// L4-glue: the translation validation of the effects mirror.
pub mod eff_refine_link;
/// L4-tokens: W0302, W0502 and W0503 of affine values and `once` values on the effects model.
pub mod affine_link;
/// L5: the effect-row checks (W0702, W0705, W0805, W0803) and E1, E4.
pub mod rows_link;
/// L5 part 2: the decision core of the facts of the row checks (the
/// made-site rule and the clause runs per operation) and the models
/// `made_site`, `per_op`.
pub mod sites_link;
/// L5 part 2: W0313 for a capability and rule (d) of the effects checker.
pub mod escape_link;
/// R-LATE: a `resume` of a captured continuation after the end of its clause.
pub mod late_link;
/// L4-tasks: W0405 of the checker and the access rule of the task model.
pub mod tasks_link;
/// L-sum: the summary check and the callee effect (gaps 3 and 4).
pub mod summary_link;
/// Vacuity guards and gap witnesses.
pub mod examples;
