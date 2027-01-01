//! The steps of the CI jobs `rust` and `coverage`: cargo commands.

use std::path::Path;

use smop::prelude::*;

/// The arguments of each cargo step, in the order of the job `rust`.
pub const FMT: &[&str] = &["fmt", "--all", "--check"];
/// See [`FMT`].
pub const CLIPPY: &[&str] = &[
    "clippy",
    "--workspace",
    "--all-targets",
    "--",
    "-D",
    "warnings",
];
/// See [`FMT`].
pub const TEST: &[&str] = &["test", "--workspace"];
/// See [`FMT`].
pub const DOC: &[&str] = &["doc", "--workspace", "--no-deps"];
/// The corpus agreement test in release, with more random cases.
pub const AGREEMENT: &[&str] = &[
    "test",
    "--release",
    "-p",
    "weft-check",
    "--test",
    "agreement_random",
];
/// The scale tests run one at a time: a test that measures its time must not
/// share the processors with the other tests.
///
/// The time bounds of the scale tests hold only in a release build. In a
/// debug build `cargo test --workspace` ignores them.
pub const SCALE: &[&str] = &[
    "test",
    "--release",
    "-p",
    "weft-check",
    "--test",
    "scale",
    "--",
    "--nocapture",
    "--test-threads=1",
];
/// The mutation test of the spec (ADR 0020), in release.
pub const SPEC_MUTANTS: &[&str] = &[
    "run",
    "--release",
    "-p",
    "weft-check",
    "--bin",
    "spec_mutants",
    "--",
];
/// The line coverage of the workspace must be at least 85 %.
pub const COVERAGE: &[&str] = &[
    "llvm-cov",
    "--workspace",
    "--fail-under-lines",
    "85",
    "--summary-only",
];

fn cargo(root: &Path, args: &[&str]) -> sh::CommandBuilder {
    sh::cargo().args(args).dir(root).echo()
}

/// `cargo fmt --all --check`.
pub fn fmt(root: &Path) -> Result<()> {
    cargo(root, FMT).run()
}

/// `cargo clippy --workspace --all-targets -- -D warnings`.
pub fn clippy(root: &Path) -> Result<()> {
    cargo(root, CLIPPY).run()
}

/// `cargo test --workspace`.
pub fn test(root: &Path) -> Result<()> {
    cargo(root, TEST).run()
}

/// `cargo doc --workspace --no-deps`, with each rustdoc warning an error.
pub fn doc(root: &Path) -> Result<()> {
    cargo(root, DOC).env("RUSTDOCFLAGS", "-D warnings").run()
}

/// The random agreement test with 2048 cases.
pub fn agreement(root: &Path) -> Result<()> {
    cargo(root, AGREEMENT).env("PROPTEST_CASES", "2048").run()
}

/// The scale tests with their time bounds.
pub fn scale(root: &Path) -> Result<()> {
    cargo(root, SCALE).run()
}

/// The mutation test of the spec on the corpus: each mutant of
/// `spec/weft.dl` must change the markers of a program, or be in the ledger
/// `spec/mutants.txt`. With `names`, only these mutants run.
pub fn spec_mutants(root: &Path, names: &[String]) -> Result<()> {
    cargo(root, SPEC_MUTANTS).args(names).run()
}

/// The line coverage (needs `cargo-llvm-cov`).
pub fn coverage(root: &Path) -> Result<()> {
    cargo(root, COVERAGE).run()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps_keep_the_gates_of_ci() {
        assert_eq!(
            CLIPPY.join(" "),
            "clippy --workspace --all-targets -- -D warnings"
        );
        assert_eq!(FMT.join(" "), "fmt --all --check");
        assert!(COVERAGE.join(" ").contains("--fail-under-lines 85"));
        assert!(SCALE.join(" ").ends_with("-- --nocapture --test-threads=1"));
        assert!(AGREEMENT.contains(&"--release"));
    }

    #[test]
    fn a_step_echoes_its_command() {
        let line = cargo(Path::new("."), TEST).to_string();
        assert!(line.contains("test --workspace"), "{line}");
    }
}
