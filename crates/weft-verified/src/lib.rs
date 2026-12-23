//! The verified core of the Weft checker.
//!
//! Verus proves the code in this crate. A normal `cargo build` compiles the same
//! code: the `verus!` macro removes specs and proofs. The production checker and
//! the interpreter call these functions.
//!
//! Verify with `verus crates/weft-verified/src/lib.rs --crate-type=lib`.

pub mod cert;
pub mod copies;
pub mod dataflow;
pub mod eff_embed;
pub mod eff_escape;
pub mod eff_names;
pub mod eff_refine;
pub mod eff_rows;
pub mod eff_sites;
pub mod factgen;
pub mod flows;
pub mod flows_linear;
pub mod flows_moves;
pub mod flows_multi;
pub mod glue;
pub mod ids;
pub mod input_facts;
pub mod ir_cells;
pub mod ir_embed;
pub mod ir_held;
pub mod ir_rc;
pub mod ir_refine;
pub mod ir_stores;
pub mod ir_temps;
pub mod ir_wf;
pub mod kont_late;
pub mod lifecycle;
pub mod modes;
pub mod pair_index;
pub mod places;
pub mod sig_rules;
pub mod sorted;
pub mod summary_check;
pub mod tables;
pub mod task_conflict;
pub mod task_modes;
pub mod tasks;
pub mod verdict;
pub mod w0301;
pub mod w0301_search;
pub mod widen;
pub mod window;
