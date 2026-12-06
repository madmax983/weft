//! The generated Lean spec (`proofs/lean/Weft/Spec/Gen.lean`) is the output of
//! `spec2lean` on `spec/weft.dl` (ADR 0002, item 10).

#[test]
fn the_lean_spec_is_up_to_date() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let path = format!("{root}/{}", weft_check::spec_lean::GEN_PATH);
    let have = std::fs::read_to_string(&path).unwrap_or_default();
    let want = weft_check::spec_lean::generate().expect("the spec passes the checks");
    assert!(
        have == want,
        "{} is not up to date: run `cargo run -p weft-check --bin spec2lean`",
        weft_check::spec_lean::GEN_PATH
    );
}
