//! The Lean proofs of Track M (ADR 0018): install elan and check the proofs.
//!
//! The check of a Lean project:
//!
//! 1. The semantics (`Weft/Sem`) has no `partial def` and no `repeat` or
//!    `while` loop: a proof must unfold it. (This text check comes first: such
//!    a loop also breaks the build of the proofs, and the error must name the
//!    loop.)
//! 2. `lake build --wfail`: each file compiles with no error and no warning.
//! 3. The sources have no `sorry`, `admit`, `native_decide`, `implemented_by`,
//!    `unsafe` and no `axiom` declaration.
//! 4. Each theorem of `THEOREMS` depends only on `propext`, `Quot.sound` and
//!    `Classical.choice` (`#print axioms`).

use std::path::{Path, PathBuf};

use smop::prelude::*;

use crate::text;

/// The axioms that a theorem of `THEOREMS` may use (ADR 0018, decision 8).
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// The environment variable that turns off the word scan (step 3). A mutation
/// row sets it, so that the row tests the axiom check and not the scan.
pub const NO_SCAN: &str = "WEFT_LEAN_NO_SCAN";

/// The installer of elan.
const ELAN_INIT: &str = "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh";

/// Whether the word scan runs: not if `WEFT_LEAN_NO_SCAN=1`.
pub fn scan_from_env() -> bool {
    std::env::var(NO_SCAN).map_or(true, |v| v != "1")
}

/// The `bin` directory of elan.
fn elan_bin() -> PathBuf {
    path::home().join(".elan").join("bin")
}

/// Installs elan with no default toolchain if it is not installed. In GitHub
/// Actions, adds its `bin` directory to `GITHUB_PATH` for the next steps.
pub fn install_elan() -> Result<()> {
    let bin = elan_bin();
    let elan = bin.join(format!("elan{}", std::env::consts::EXE_SUFFIX));
    if !elan.is_file() {
        sh::shell(&format!(
            "curl -sSfL {ELAN_INIT} | sh -s -- -y --default-toolchain none"
        ))
        .echo()
        .run()?;
    }
    if let Ok(file) = std::env::var("GITHUB_PATH") {
        fs::append(file, format!("{}\n", bin.display()))?;
    }
    Ok(())
}

/// The `lake` program: on `PATH`, else in the `bin` directory of elan.
pub fn lake() -> Result<PathBuf> {
    if let Ok(p) = path::which("lake") {
        return Ok(p);
    }
    let p = elan_bin().join(format!("lake{}", std::env::consts::EXE_SUFFIX));
    ensure!(
        p.is_file(),
        "lake is not on PATH (install elan, see proofs/lean/README.md)"
    );
    Ok(p)
}

/// The lines of the files below `dir` (relative to `base`) that match
/// `pattern`, as `path:line:text`. Only files with a name that ends with
/// `suffix`. `dir` can be a file.
pub fn grep(base: &Path, dirs: &[&str], suffix: &str, pattern: &str) -> Result<Vec<String>> {
    let re = re::compile(pattern)?;
    let mut files = Vec::new();
    for d in dirs {
        if base.join(d).is_file() {
            files.push((*d).to_owned());
        }
    }
    files.extend(text::files_below(base, dirs, suffix)?);
    let mut out = Vec::new();
    for f in files {
        let src = fs::read_string(base.join(&f))?;
        for (i, line) in src.lines().enumerate() {
            if re.is_match(line) {
                out.push(format!("{f}:{}:{line}", i + 1));
            }
        }
    }
    Ok(out)
}

/// A `partial def` (a proof cannot unfold it: the machine must be total, M5).
const PARTIAL: &str = r"^\s*(private\s+)?partial\s+def";
/// A `repeat` or `while` loop: they use `repeatM`, which a proof cannot unfold
/// either. Use `for _ in [0:n]` with a bound.
const LOOP: &str = r"^\s*(repeat|while)(\s|$)";
/// The forbidden words of step 3.
const FORBIDDEN: &str =
    r"\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*(private\s+|protected\s+)?axiom\s";

/// Step 1: the semantics is total.
pub fn check_total(dir: &Path) -> Result<()> {
    let bad = grep(dir, &["Weft/Sem"], "", PARTIAL)?;
    ensure!(
        bad.is_empty(),
        "a partial def in the semantics (Weft/Sem):\n{}",
        bad.join("\n")
    );
    let bad = grep(dir, &["Weft/Sem"], "", LOOP)?;
    ensure!(
        bad.is_empty(),
        "a repeat or while loop in the semantics (Weft/Sem):\n{}",
        bad.join("\n")
    );
    Ok(())
}

/// Step 3: no forbidden words.
pub fn check_words(dir: &Path) -> Result<()> {
    let bad = grep(dir, &["Weft", "Weft.lean"], ".lean", FORBIDDEN)?;
    ensure!(
        bad.is_empty(),
        "forbidden words in the Lean sources:\n{}",
        bad.join("\n")
    );
    Ok(())
}

/// The theorem names of a `THEOREMS` file. An empty list is an error.
pub fn theorems(list: &str) -> Result<Vec<String>> {
    let names = text::list_lines(list);
    ensure!(!names.is_empty(), "THEOREMS lists no theorem");
    Ok(names)
}

/// The Lean file that prints the axioms of `names`.
pub fn axioms_file(names: &[String]) -> String {
    let mut s = "import Weft\n".to_owned();
    for n in names {
        s.push_str("#print axioms ");
        s.push_str(n);
        s.push('\n');
    }
    s
}

/// Checks the output of `#print axioms` for `want` theorems. Gives the line
/// to print.
pub fn judge_axioms(out: &str, want: usize) -> Result<String> {
    let report =
        re::compile(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])")?;
    let mut seen = 0;
    let mut bad = Vec::new();
    for c in report.captures_iter(out) {
        seen += 1;
        let mut used: Vec<&str> = c
            .get(3)
            .map_or("", |m| m.as_str())
            .split(',')
            .map(str::trim)
            .filter(|a| !a.is_empty() && !ALLOWED_AXIOMS.contains(a))
            .collect();
        used.sort_unstable();
        used.dedup();
        if !used.is_empty() {
            bad.push(format!("{}: {used:?}", &c[1]));
        }
    }
    if seen != want {
        println!("{out}");
        bail!("{seen} axiom reports for {want} theorems");
    }
    ensure!(
        bad.is_empty(),
        "theorems with other axioms:\n{}",
        bad.join("\n")
    );
    Ok(format!("{seen} theorems, axioms ok"))
}

/// Checks the Lean project in `dir` (steps 1-4). `scan` turns step 3 on.
pub fn verify(dir: &Path, scan: bool) -> Result<()> {
    verify_with(dir, scan, &lake()?)
}

/// [`verify`] with the `lake` program `lake`.
pub fn verify_with(dir: &Path, scan: bool, lake: &Path) -> Result<()> {
    println!("== total semantics");
    check_total(dir)?;

    println!("== lake build");
    sh::cmd(lake)
        .args(["build", "--wfail"])
        .dir(dir)
        .echo()
        .run()?;

    if scan {
        println!("== forbidden words");
        check_words(dir)?;
    } else {
        println!("== forbidden words: skipped ({NO_SCAN}, a mutation row)");
    }

    println!("== axioms");
    let names = theorems(&fs::read_string(dir.join("THEOREMS"))?)?;
    let tmp = fs::temp_dir()?;
    let file = tmp.path().join("Axioms.lean");
    fs::write_string(&file, axioms_file(&names))?;
    let got = sh::cmd(lake)
        .args(["env", "lean"])
        .arg(&file)
        .dir(dir)
        .capture()?;
    let out = format!("{}{}", got.stdout(), got.stderr());
    if !got.success() {
        eprintln!("{out}");
        bail!("the axiom check did not run");
    }
    println!("{}", judge_axioms(&out, names.len())?);
    println!("== proofs/lean ok");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(files: &[(&str, &str)]) -> Result<fs::TempDir> {
        let dir = fs::temp_dir()?;
        for (name, body) in files {
            fs::write_with_parents(dir.path().join(name), body)?;
        }
        Ok(dir)
    }

    #[test]
    fn the_semantics_must_be_total() -> Result<()> {
        let ok = project(&[(
            "Weft/Sem/A.lean",
            "def f := 1\n-- partial def in a comment\n",
        )])?;
        check_total(ok.path())?;
        let p = project(&[("Weft/Sem/A.lean", "x\n  private partial def f := f\n")])?;
        let err = check_total(p.path()).err().context("no error")?;
        assert!(err
            .to_string()
            .starts_with("a partial def in the semantics"));
        assert!(err.to_string().contains("Weft/Sem/A.lean:2:"), "{err}");
        let l = project(&[("Weft/Sem/B.lean", "  while true do\n")])?;
        let err = check_total(l.path()).err().context("no error")?;
        assert!(err.to_string().starts_with("a repeat or while loop"));
        Ok(())
    }

    #[test]
    fn forbidden_words_are_found() -> Result<()> {
        let ok = project(&[
            ("Weft.lean", "import Weft.A\n"),
            ("Weft/A.lean", "theorem t : True := trivial -- sorryish\n"),
            ("Weft/notes.md", "sorry\n"),
        ])?;
        check_words(ok.path())?;
        for bad in [
            "  exact sorry\n",
            "protected axiom x : False\n",
            "@[implemented_by g] def f := 1\n",
        ] {
            let p = project(&[("Weft.lean", ""), ("Weft/A.lean", bad)])?;
            let err = check_words(p.path()).err().context("no error")?;
            assert!(err
                .to_string()
                .starts_with("forbidden words in the Lean sources"));
        }
        let p = project(&[("Weft.lean", "axiom a : False\n")])?;
        assert!(check_words(p.path()).is_err());
        Ok(())
    }

    #[test]
    fn theorems_skip_comments() -> Result<()> {
        let names = theorems("# a\nWeft.x\n\nWeft.y\n")?;
        assert_eq!(names, vec!["Weft.x", "Weft.y"]);
        assert!(theorems("# none\n").is_err());
        assert_eq!(
            axioms_file(&names),
            "import Weft\n#print axioms Weft.x\n#print axioms Weft.y\n"
        );
        Ok(())
    }

    #[test]
    fn axioms_are_judged() -> Result<()> {
        let out = "'Weft.a' does not depend on any axioms\n'Weft.b' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n";
        assert_eq!(judge_axioms(out, 2)?, "2 theorems, axioms ok");
        let err = judge_axioms(out, 3).err().context("no error")?;
        assert_eq!(
            err.to_string(),
            "2 axioms reports for 3 theorems".replace("axioms reports", "axiom reports")
        );
        let bad = "'Weft.c' depends on axioms: [propext, sorryAx, Weft.myAxiom]\n";
        let err = judge_axioms(bad, 1).err().context("no error")?;
        assert!(err.to_string().starts_with("theorems with other axioms"));
        assert!(
            err.to_string()
                .contains("Weft.c: [\"Weft.myAxiom\", \"sorryAx\"]"),
            "{err}"
        );
        Ok(())
    }

    #[test]
    fn the_scan_is_on_by_default() {
        // The test process does not set the variable.
        if std::env::var(NO_SCAN).is_err() {
            assert!(scan_from_env());
        }
    }

    #[cfg(unix)]
    mod fake {
        use super::super::*;
        use crate::testkit::{fakes, tree};

        const PROJECT: [(&str, &str); 3] = [
            ("Weft.lean", "import Weft.Sem.A\n"),
            ("Weft/Sem/A.lean", "def f := 1\n"),
            ("THEOREMS", "# list\nWeft.a\nWeft.b\n"),
        ];

        fn verify_err(extra: (&str, &str), scan: bool) -> Result<String> {
            let f = fakes()?;
            let mut files = PROJECT.to_vec();
            files.push(extra);
            let dir = tree(&files)?;
            let err = verify_with(dir.path(), scan, &f.lake)
                .err()
                .context("no error")?;
            Ok(err.to_string())
        }

        #[test]
        fn a_good_project_passes() -> Result<()> {
            let f = fakes()?;
            let dir = tree(&PROJECT)?;
            verify_with(dir.path(), true, &f.lake)?;
            verify_with(dir.path(), false, &f.lake)
        }

        #[test]
        fn each_step_can_fail() -> Result<()> {
            assert!(
                verify_err(("Weft/Sem/B.lean", "partial def g := g\n"), true)?
                    .starts_with("a partial def")
            );
            assert!(verify_err(("BROKEN", ""), true)?.contains("lake"));
            assert!(verify_err(("Weft/C.lean", "theorem t := sorry\n"), true)?
                .starts_with("forbidden words"));
            assert!(verify_err(("NOENV", ""), true)?.contains("did not run"));
            assert!(verify_err(("THEOREMS", "Weft.xBad\n"), false)?
                .starts_with("theorems with other axioms"));
            assert!(verify_err(("THEOREMS", "# none\n"), true)?.contains("no theorem"));
            Ok(())
        }

        #[test]
        fn install_elan_adds_the_path_in_ci() -> Result<()> {
            // Only when elan is here: the test must not download it.
            if !elan_bin().join("elan").is_file() {
                return Ok(());
            }
            install_elan()?;
            assert!(lake().is_ok());
            Ok(())
        }
    }
}
