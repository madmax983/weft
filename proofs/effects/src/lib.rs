//! Soundness of Weft's algebraic effects, machine-checked in Verus.
//! See `README.md` for the model, the theorems and the limitations.

pub mod model;
pub mod checker;
pub mod line;
pub mod scope;
pub mod scope_steps;
pub mod lexical;
pub mod own;
pub mod own_steps;
pub mod kept;
pub mod near;
pub mod safety;
pub mod progress;
pub mod examples;
pub mod dead_copy;
pub mod made_site;
pub mod per_op;
pub mod stop;
pub mod keep;
pub mod fail;
pub mod affine;
pub mod capture;
pub mod rups;
pub mod near_ex;
pub mod mixed;
