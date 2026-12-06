//! The JSON form of a program: `weft ir --json`.
//!
//! Track M (ADR 0018) reads this form into Lean (`proofs/lean/Weft/IR`). Each type
//! of the IR has the default form of `serde`: a struct is an object, an enum
//! variant with no fields is a string, a variant with one field is `{"Name": v}`,
//! a variant with more fields is `{"Name": [a, b]}` and a variant with named fields
//! is `{"Name": {"field": v}}`. An id is a number. The origins (source spans) are
//! not in the JSON form.

use serde::Serialize;

use crate::{
    ty::{AdtDecl, EffectDecl},
    Program, Ty, TyId, TyTable,
};

/// The version of the JSON form. A change of the IR types that changes the
/// form must increase it, and `proofs/lean/Weft/IR/Syntax.lean` must follow.
pub const VERSION: u32 = 2;

/// The type table of the JSON form: the type of each [`TyId`], in order.
#[derive(Serialize)]
struct TyView<'a> {
    tys: Vec<&'a Ty>,
    adts: &'a [AdtDecl],
    effects: &'a [EffectDecl],
}

/// The JSON document.
#[derive(Serialize)]
struct Doc<'a> {
    version: u32,
    /// The profile of the program: no root handlers (`--no-runtime`). Then no
    /// handler takes an operation that the program does not handle itself.
    no_runtime: bool,
    tys: TyView<'a>,
    program: &'a Program,
}

/// Returns the JSON form of `program` with its type table and its profile
/// (`no_runtime`).
///
/// # Errors
///
/// If `serde_json` cannot write the form. The IR types have no map with keys
/// that are not strings, so this does not occur.
pub fn to_json(
    program: &Program,
    tys: &TyTable,
    no_runtime: bool,
) -> Result<String, serde_json::Error> {
    let all = (0..tys.len())
        .filter_map(|i| tys.try_get(TyId(crate::id_of(i))))
        .collect();
    let doc = Doc {
        version: VERSION,
        no_runtime,
        tys: TyView {
            tys: all,
            adts: tys.adts(),
            effects: tys.effects(),
        },
        program,
    };
    serde_json::to_string(&doc)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Ty, TyTable};

    #[test]
    fn an_empty_program_has_the_unit_type() {
        let mut tys = TyTable::new();
        let b = tys.intern(Ty::Bool);
        assert_eq!(b, TyId(1));
        let s = to_json(&Program::default(), &tys, false).expect("json");
        let v: serde_json::Value = serde_json::from_str(&s).expect("parse");
        assert_eq!(v["version"], VERSION);
        assert_eq!(v["no_runtime"], false);
        assert_eq!(v["tys"]["tys"], serde_json::json!(["Unit", "Bool"]));
        assert_eq!(v["program"]["bodies"], serde_json::json!([]));
    }

    #[test]
    fn variants_have_the_serde_forms() {
        use crate::{BlockId, LocalId, Operand, Place, Proj, StmtKind, TermKind};
        let goto = serde_json::to_value(TermKind::Goto(BlockId(3))).expect("json");
        assert_eq!(goto, serde_json::json!({"Goto": 3}));
        let p = Place {
            local: LocalId(1),
            proj: vec![Proj::Field(crate::FieldIdx(2))],
        };
        let st = serde_json::to_value(StmtKind::Bounds(p.clone(), Operand::Copy(p))).expect("json");
        assert_eq!(
            st,
            serde_json::json!({"Bounds": [
                {"local": 1, "proj": [{"Field": 2}]},
                {"Copy": {"local": 1, "proj": [{"Field": 2}]}}
            ]})
        );
        let ret = serde_json::to_value(TermKind::Return).expect("json");
        assert_eq!(ret, serde_json::json!("Return"));
        // A `serde_json::Value` cannot hold a `u128`, so this case uses the text.
        let sw = serde_json::to_string(&TermKind::Switch {
            on: Operand::Const(crate::Const::Bool(true)),
            arms: vec![(u128::MAX, BlockId(1))],
            otherwise: BlockId(2),
        })
        .expect("json");
        assert_eq!(
            sw,
            r#"{"Switch":{"on":{"Const":{"Bool":true}},"arms":[[340282366920938463463374607431768211455,1]],"otherwise":2}}"#
        );
    }
}
