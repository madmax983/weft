//! The Verus steps: build Verus, verify the proof crates and the verified
//! exec core (ADR 0008).

use std::path::{Path, PathBuf};

use smop::prelude::*;

use crate::{copies, lean};

/// A Verus proof crate in `proofs/`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum ProofCrate {
    /// The borrowing model (B1-B6).
    Borrowing,
    /// The effects model (E1-E5).
    Effects,
    /// The link between the exec core and the models.
    Link,
}

impl ProofCrate {
    /// All proof crates, in the order of verification. A missing one is an
    /// error: the gate must not pass without its proofs.
    pub const ALL: [Self; 3] = [Self::Borrowing, Self::Effects, Self::Link];

    /// The directory name in `proofs/`.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Borrowing => "borrowing",
            Self::Effects => "effects",
            Self::Link => "link",
        }
    }
}

/// How to start Verus.
#[derive(Clone, Debug)]
pub struct Verus {
    program: PathBuf,
    z3: Option<PathBuf>,
}

impl Verus {
    /// Verus of the checkout `dir` (its release build and its Z3), or `verus`
    /// on `PATH` if `dir` is `None`.
    pub fn new(dir: Option<&Path>) -> Self {
        dir.map_or_else(
            || Self {
                program: PathBuf::from("verus"),
                z3: None,
            },
            |dir| {
                let source = dir.join("source");
                Self {
                    program: source.join("target-verus/release/verus"),
                    z3: Some(source.join("z3")),
                }
            },
        )
    }

    /// Verus as the program `program`, with the Z3 of its environment.
    #[cfg(test)]
    pub fn at(program: &Path) -> Self {
        Self {
            program: program.to_path_buf(),
            z3: None,
        }
    }

    /// A Verus command that verifies the crate root `lib` as a library.
    pub fn lib(&self, lib: &str, args: &[String]) -> sh::CommandBuilder {
        let mut cmd = sh::cmd(&self.program)
            .args([lib, "--crate-type=lib"])
            .args(args);
        if let Some(z3) = &self.z3 {
            cmd = cmd.env("VERUS_Z3_PATH", z3);
        }
        cmd
    }
}

/// The toolchain channel of a `rust-toolchain.toml`.
pub fn toolchain_channel(toml: &str) -> Option<String> {
    toml.lines().find_map(|l| {
        l.strip_prefix("channel = \"")
            .and_then(|rest| rest.strip_suffix('"'))
            .map(str::to_owned)
    })
}

/// Builds Verus from source in the checkout `dir`: its toolchain, Z3, then
/// `vargo build --release`.
pub fn build(dir: &Path) -> Result<()> {
    let source = dir.join("source");
    ensure!(
        source.is_dir(),
        "{} is not a Verus checkout (no source/)",
        dir.display()
    );
    let toml = fs::read_string(dir.join("rust-toolchain.toml"))?;
    let channel = toolchain_channel(&toml).context("no channel in rust-toolchain.toml")?;
    sh::cmd("rustup")
        .args(["toolchain", "install", &channel, "--profile", "minimal"])
        .args(["-c", "rustc-dev,llvm-tools,rust-src"])
        .dir(&source)
        .echo()
        .run()?;
    sh::cmd("./tools/get-z3.sh").dir(&source).echo().run()?;
    // `activate` is a bash file of Verus that sets up `vargo`.
    sh::cmd("bash")
        .args(["-c", "source ../tools/activate && vargo build --release"])
        .dir(&source)
        .echo()
        .run()
}

/// Verifies one proof crate. The link first checks its includes.
pub fn verify_crate(root: &Path, verus: &Verus, krate: ProofCrate, args: &[String]) -> Result<()> {
    let dir = root.join("proofs").join(krate.name());
    if krate == ProofCrate::Link {
        copies::finish(&copies::check(&dir)?)?;
    }
    verus.lib("src/lib.rs", args).dir(&dir).echo().run()
}

/// The paths that must exist before any proof runs.
pub fn required_files() -> Vec<String> {
    let mut out: Vec<String> = ProofCrate::ALL
        .iter()
        .map(|c| format!("proofs/{}/src/lib.rs", c.name()))
        .collect();
    out.push("crates/weft-verified/src/lib.rs".to_owned());
    out
}

/// Verifies all proof crates, `crates/weft-verified`, and the Lean proofs if
/// `with_lean`. `args` go to each Verus run.
pub fn verify_all(root: &Path, verus: &Verus, with_lean: bool, args: &[String]) -> Result<()> {
    for f in required_files() {
        ensure!(root.join(&f).is_file(), "{f} is missing");
    }
    for krate in ProofCrate::ALL {
        println!("== proofs/{}", krate.name());
        verify_crate(root, verus, krate, args)?;
    }
    println!("== crates/weft-verified");
    verus
        .lib("../crates/weft-verified/src/lib.rs", args)
        .dir(root.join("proofs"))
        .echo()
        .run()?;
    if with_lean {
        println!("== proofs/lean");
        lean::verify(&root.join("proofs/lean"), lean::scan_from_env())
    } else {
        println!("== proofs/lean: skipped here (--no-lean: its own CI job runs it)");
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::OsString;

    fn program(verus: &Verus) -> OsString {
        verus.program.clone().into_os_string()
    }

    #[test]
    fn the_channel_comes_from_the_toolchain_file() {
        let toml = "[toolchain]\nchannel = \"1.88.0\"\ncomponents = []\n";
        assert_eq!(toolchain_channel(toml).as_deref(), Some("1.88.0"));
        assert_eq!(toolchain_channel("[toolchain]\n"), None);
    }

    #[test]
    fn verus_of_a_checkout_uses_its_build_and_z3() {
        let v = Verus::new(Some(Path::new("/v")));
        assert_eq!(
            program(&v),
            OsString::from("/v/source/target-verus/release/verus")
        );
        let line = v.lib("src/lib.rs", &["--rlimit".to_owned()]).to_string();
        assert!(
            line.contains("src/lib.rs --crate-type=lib --rlimit"),
            "{line}"
        );
        assert_eq!(program(&Verus::new(None)), OsString::from("verus"));
    }

    #[test]
    fn all_proof_crates_are_required() {
        let files = required_files();
        assert_eq!(files.len(), 4);
        assert!(files.contains(&"proofs/link/src/lib.rs".to_owned()));
        assert_eq!(
            ProofCrate::ALL.map(ProofCrate::name),
            ["borrowing", "effects", "link"]
        );
    }

    #[test]
    fn a_missing_proof_crate_fails_before_verus_runs() -> Result<()> {
        let dir = fs::temp_dir()?;
        let err = verify_all(dir.path(), &Verus::new(None), false, &[])
            .err()
            .context("no error")?;
        assert!(err
            .to_string()
            .contains("proofs/borrowing/src/lib.rs is missing"));
        Ok(())
    }

    #[test]
    fn build_needs_a_checkout() -> Result<()> {
        let dir = fs::temp_dir()?;
        let err = build(dir.path()).err().context("no error")?;
        assert!(err.to_string().contains("not a Verus checkout"));
        Ok(())
    }

    #[cfg(unix)]
    mod fake {
        use super::super::*;
        use crate::testkit::{fakes, link_tree, tree};

        #[test]
        fn verify_all_runs_each_crate() -> Result<()> {
            let f = fakes()?;
            let root = tree(&[])?;
            link_tree(root.path())?;
            let v = Verus::at(&f.verus);
            verify_all(root.path(), &v, false, &["--rlimit=1".into()])?;
            verify_crate(root.path(), &v, ProofCrate::Effects, &[])
        }

        #[test]
        fn a_failing_crate_or_link_fails() -> Result<()> {
            let f = fakes()?;
            let root = tree(&[])?;
            link_tree(root.path())?;
            let v = Verus::at(&f.verus);
            fs::write_string(root.path().join("proofs/effects/src/lib.rs"), "MUTANT\n")?;
            assert!(verify_all(root.path(), &v, false, &[]).is_err());
            fs::write_string(root.path().join("proofs/link/INCLUDES"), "other.rs\n")?;
            let err = verify_crate(root.path(), &v, ProofCrate::Link, &[])
                .err()
                .context("no error")?;
            assert!(err.to_string().starts_with("check-copies"), "{err}");
            Ok(())
        }

        #[test]
        fn build_runs_the_steps_of_a_checkout() -> Result<()> {
            // A checkout with a toolchain file and no rustup step that can
            // work fails at the first command, after the checks.
            let root = tree(&[
                ("v/source/x", ""),
                ("v/rust-toolchain.toml", "[toolchain]\n"),
            ])?;
            let err = build(&root.path().join("v")).err().context("no error")?;
            assert!(err.to_string().contains("no channel"), "{err}");
            Ok(())
        }
    }
}
