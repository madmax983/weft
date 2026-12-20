//! The Weft production checker.
//!
//! [`check`] runs the specialized rules on the facts of one function.
//! [`bridge::check_spec`] runs `spec/weft.dl` on the same facts with the Datalog
//! engine. The two results must be equal: [`driver::agreement`] compares them,
//! and it compares the evidence of the checker with the spec too
//! ([`evidence`]).

pub mod bridge;
pub mod codes;
pub mod diagnose;
pub mod driver;
pub mod evidence;
mod flows;
pub mod proof;
pub mod rules;
pub mod spec_lean;
pub mod spec_mutants;

pub use driver::{
    agreement, check_analysis, check_analysis_with, check_source, BodyCheck, Checked,
};
pub use rules::{
    check, check_counted, invalidated_at, try_check, try_check_counted, Cause, Conflict,
    IllFormedFacts, Invalidation, Report, Work,
};

#[cfg(test)]
mod tests;
