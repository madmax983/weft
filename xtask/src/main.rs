//! `cargo xtask <task>`: the CI tasks of Weft (ADR 0019).
//!
//! Each CI step is one task. Each CI job is the task `ci <job>`, which runs
//! the steps of the job in order. The workflow only calls these tasks, so a
//! developer can run each step of CI on any machine with `cargo xtask`.

mod copies;
mod corpus;
mod diff_run;
mod lean;
mod mutations;
mod rust;
mod syntax;
#[cfg(all(test, unix))]
mod testkit;
mod text;
mod verus;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use smop::prelude::*;

/// The command line of `cargo xtask`.
#[derive(Parser)]
#[command(name = "xtask", about = "The CI tasks of Weft (ADR 0019)")]
struct Cli {
    #[command(subcommand)]
    task: Task,
}

/// A task.
#[derive(Subcommand)]
enum Task {
    /// Run all steps of a CI job.
    Ci {
        /// The job.
        job: Job,
        /// The Verus checkout (job `verus`). It must hold `source/`.
        #[arg(long, default_value = "verus")]
        verus_dir: PathBuf,
    },
    /// `cargo fmt --all --check`.
    Fmt,
    /// `cargo clippy --workspace --all-targets -- -D warnings`.
    Clippy,
    /// `cargo test --workspace`.
    Test,
    /// `cargo doc --workspace --no-deps` with `-D warnings`.
    Doc,
    /// The random agreement test in release, with more cases.
    Agreement,
    /// The scale tests in release, with their time bounds.
    Scale,
    /// The line coverage of the workspace (at least 85 %).
    Coverage,
    /// Build Verus from source in a Verus checkout.
    VerusBuild {
        /// The Verus checkout. It must hold `source/`.
        #[arg(long, default_value = "verus")]
        dir: PathBuf,
    },
    /// Verify all proof crates, `crates/weft-verified` and the Lean proofs.
    Verify {
        /// Do not verify the Lean proofs (the CI job `lean` verifies them).
        #[arg(long)]
        no_lean: bool,
        #[command(flatten)]
        verus: VerusArgs,
        /// More arguments for each Verus run.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Verify one proof crate (`borrowing`, `effects` or `link`).
    VerifyCrate {
        /// The proof crate.
        name: verus::ProofCrate,
        #[command(flatten)]
        verus: VerusArgs,
        /// More arguments for Verus.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Check that `proofs/link` includes its sources and has no shadow copies.
    CheckCopies,
    /// Run the mutation tests of a Verus proof crate (ADR 0008).
    VerusMutations {
        /// The proof crate.
        name: verus::ProofCrate,
        #[command(flatten)]
        verus: VerusArgs,
        /// The mutations to run (all if none).
        names: Vec<String>,
    },
    /// Check that each mutation of the Verus proof crates applies to the
    /// sources and changes them (no Verus).
    MutationPatches,
    /// Install elan (the Lean toolchain manager) if it is not installed.
    InstallElan,
    /// Check that the Lean IR types copy the types of `crates/weft-ir`.
    LeanSyntax,
    /// Check the Lean proofs of Track M (ADR 0018).
    LeanVerify {
        /// The Lean project (default `proofs/lean`).
        #[arg(long)]
        dir: Option<PathBuf>,
    },
    /// Run the mutation tests of the Lean proofs.
    LeanMutations {
        /// The mutations to run (all if none).
        names: Vec<String>,
    },
    /// Read the IR of each corpus program into Lean (stage M1 and later).
    IrCorpus {
        /// Also show why bodies are out of the scalar fragment.
        #[arg(long)]
        why: bool,
    },
    /// The Lean Datalog evaluator against the spec runner (stage M3).
    SpecAgree,
    /// `FactsOf` on the corpus (stage M4).
    FactsOf,
    /// The Lean machine against the interpreter (stage M2).
    DiffRun {
        /// The seed of the scheduler.
        #[arg(long, default_value_t = 0)]
        seed: u64,
        /// Show each program.
        #[arg(short, long)]
        verbose: bool,
    },
}

/// A CI job of `.github/workflows/ci.yml`.
#[derive(Clone, Copy, ValueEnum)]
enum Job {
    /// fmt, clippy, test, doc, mutation-patches, agreement, scale.
    Rust,
    /// The line coverage.
    Coverage,
    /// Build Verus, then verify (not Lean).
    Verus,
    /// The Lean proofs and the checks of the corpus against Lean.
    Lean,
}

/// Where Verus is.
#[derive(clap::Args)]
struct VerusArgs {
    /// A Verus checkout with a release build. With no value, `verus` must be
    /// on `PATH`.
    #[arg(long)]
    verus_dir: Option<PathBuf>,
}

impl VerusArgs {
    /// The Verus tool. A relative checkout is relative to `root`, because the
    /// tasks run Verus in the directories of the proof crates.
    fn tool(&self, root: &Path) -> verus::Verus {
        let dir = self.verus_dir.as_ref().map(|d| root.join(d));
        verus::Verus::new(dir.as_deref())
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run(cli.task) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err:#}");
            ExitCode::from(sh::exit_code(&err).unwrap_or(1))
        }
    }
}

fn run(task: Task) -> Result<()> {
    let root = path::workspace_root()?;
    let root = root.as_path();
    match task {
        Task::Ci { job, verus_dir } => ci(root, job, &verus_dir),
        Task::Fmt => rust::fmt(root),
        Task::Clippy => rust::clippy(root),
        Task::Test => rust::test(root),
        Task::Doc => rust::doc(root),
        Task::Agreement => rust::agreement(root),
        Task::Scale => rust::scale(root),
        Task::Coverage => rust::coverage(root),
        Task::VerusBuild { dir } => verus::build(&root.join(dir)),
        Task::Verify {
            no_lean,
            verus,
            args,
        } => verus::verify_all(root, &verus.tool(root), !no_lean, &args),
        Task::VerifyCrate { name, verus, args } => {
            verus::verify_crate(root, &verus.tool(root), name, &args)
        }
        Task::CheckCopies => copies::run(root),
        Task::VerusMutations { name, verus, names } => {
            mutations::verus(root, &verus.tool(root), name, &names)
        }
        Task::MutationPatches => mutations::patches(root),
        Task::InstallElan => lean::install_elan(),
        Task::LeanSyntax => syntax::run(root),
        Task::LeanVerify { dir } => {
            let dir = dir.map_or_else(|| root.join("proofs/lean"), |d| root.join(d));
            lean::verify(&dir, lean::scan_from_env())
        }
        Task::LeanMutations { names } => mutations::lean(root, &names),
        Task::IrCorpus { why } => corpus::ir_corpus(root, why),
        Task::SpecAgree => corpus::spec_agree(root),
        Task::FactsOf => corpus::facts_of(root),
        Task::DiffRun { seed, verbose } => diff_run::run(root, seed, verbose),
    }
}

/// Runs the steps of a CI job in the order of the workflow.
fn ci(root: &Path, job: Job, verus_dir: &Path) -> Result<()> {
    match job {
        Job::Rust => {
            rust::fmt(root)?;
            rust::clippy(root)?;
            rust::test(root)?;
            rust::doc(root)?;
            mutations::patches(root)?;
            rust::agreement(root)?;
            rust::scale(root)
        }
        Job::Coverage => rust::coverage(root),
        Job::Verus => {
            let dir = root.join(verus_dir);
            verus::build(&dir)?;
            let tool = verus::Verus::new(Some(&dir));
            verus::verify_all(root, &tool, false, &[])
        }
        Job::Lean => {
            lean::install_elan()?;
            syntax::run(root)?;
            lean::verify(&root.join("proofs/lean"), true)?;
            mutations::lean(root, &[])?;
            corpus::ir_corpus(root, false)?;
            corpus::spec_agree(root)?;
            corpus::facts_of(root)?;
            diff_run::run(root, 0, false)?;
            diff_run::run(root, 7, false)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_relative_verus_dir_is_below_the_root() {
        let args = VerusArgs {
            verus_dir: Some(PathBuf::from("verus")),
        };
        let line = args
            .tool(Path::new("/repo"))
            .lib("src/lib.rs", &[])
            .to_string();
        assert!(
            line.starts_with("/repo/verus/source/target-verus/release/verus "),
            "{line}"
        );
        let abs = VerusArgs {
            verus_dir: Some(PathBuf::from("/v")),
        };
        let line = abs.tool(Path::new("/repo")).lib("x", &[]).to_string();
        assert!(line.starts_with("/v/source/"), "{line}");
    }

    #[test]
    fn each_task_parses() {
        let lines: [&[&str]; 23] = [
            &["ci", "rust"],
            &["ci", "verus", "--verus-dir", "v"],
            &["fmt"],
            &["clippy"],
            &["test"],
            &["doc"],
            &["agreement"],
            &["scale"],
            &["coverage"],
            &["verus-build", "--dir", "v"],
            &[
                "verify",
                "--no-lean",
                "--verus-dir",
                "v",
                "--",
                "--rlimit=2",
            ],
            &["verify-crate", "link"],
            &["check-copies"],
            &["verus-mutations", "effects", "call", "--verus-dir", "v"],
            &["mutation-patches"],
            &["install-elan"],
            &["lean-syntax"],
            &["lean-verify", "--dir", "d"],
            &["lean-mutations", "m0a"],
            &["ir-corpus", "--why"],
            &["spec-agree"],
            &["facts-of"],
            &["diff-run", "--seed", "7", "-v"],
        ];
        for line in lines {
            let args = std::iter::once("xtask").chain(line.iter().copied());
            assert!(Cli::try_parse_from(args).is_ok(), "{line:?}");
        }
        assert!(Cli::try_parse_from(["xtask", "ci", "nope"]).is_err());
        assert!(Cli::try_parse_from(["xtask", "verify-crate", "lean"]).is_err());
    }

    #[test]
    fn a_task_runs_in_the_workspace() -> Result<()> {
        // `check-copies` and `lean-syntax` need no tool.
        run(Task::CheckCopies)?;
        run(Task::LeanSyntax)
    }
}
