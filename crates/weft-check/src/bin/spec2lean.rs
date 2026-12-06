//! `spec2lean`: writes `proofs/lean/Weft/Spec/Gen.lean` from `spec/weft.dl`.
//!
//! Usage: `cargo run -p weft-check --bin spec2lean` (from the root of the
//! repository). With `--stdout`, it prints the text and writes no file.

use std::process::ExitCode;

fn main() -> ExitCode {
    let text = match weft_check::spec_lean::generate() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("spec2lean: the spec does not pass the checks: {e}");
            return ExitCode::FAILURE;
        }
    };
    if std::env::args().any(|a| a == "--stdout") {
        print!("{text}");
        return ExitCode::SUCCESS;
    }
    match std::fs::write(weft_check::spec_lean::GEN_PATH, text) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!(
                "spec2lean: cannot write {}: {e} (run it from the root of the repository)",
                weft_check::spec_lean::GEN_PATH
            );
            ExitCode::FAILURE
        }
    }
}
