//! The effects development: the abstract machine, the checker and the
//! theorems E1 to E5 (source: `proofs/effects/src/`). The files refer to each
//! other with `super::`, so they are modules of this module, with the names of
//! their home crate. The borrowing model keeps the name `crate::model`.

#[path = "../../../effects/src/model.rs"]
pub mod model;
#[path = "../../../effects/src/checker.rs"]
pub mod checker;
#[path = "../../../effects/src/scope.rs"]
pub mod scope;
#[path = "../../../effects/src/scope_steps.rs"]
pub mod scope_steps;
#[path = "../../../effects/src/lexical.rs"]
pub mod lexical;
#[path = "../../../effects/src/own.rs"]
pub mod own;
#[path = "../../../effects/src/own_steps.rs"]
pub mod own_steps;
#[path = "../../../effects/src/kept.rs"]
pub mod kept;
#[path = "../../../effects/src/near.rs"]
pub mod near;
#[path = "../../../effects/src/safety.rs"]
pub mod safety;
#[path = "../../../effects/src/progress.rs"]
pub mod progress;
#[path = "../../../effects/src/made_site.rs"]
pub mod made_site;
#[path = "../../../effects/src/per_op.rs"]
pub mod per_op;
