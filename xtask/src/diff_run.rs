//! `cargo xtask diff-run`: the differential test of the Lean machine (Track M,
//! stage M2).
//!
//! For each corpus program with `fn main`, run it on the interpreter
//! (`weft run`, with `--unchecked` for a program that the checker rejects) and
//! on the Lean machine (`weftir run`), and compare the printed lines and the
//! end (a normal end or a stop). A program that reaches a construct that the
//! Lean machine does not run yet (`status: unsupported`) is out of the test;
//! the task counts it by its reason. A `status: ub` on a program that the
//! checker accepts is an error: M-SAFE says that it cannot occur. On a
//! rejected program, UB can occur; the task compares the lines before it.
//!
//! Both machines run with one worker and a quantum so large that no task
//! yields at a loop back edge (`--quantum`): then the tasks switch only at
//! suspension points, and the seeded scheduler (`rng.rs`) makes the same
//! choices on both.

use std::collections::BTreeMap;
use std::path::Path;
use std::time::Duration;

use smop::prelude::*;

use crate::corpus::Tools;
use crate::text;

/// The corpus directories of the test.
const DIRS: [&str; 3] = [
    "tests/programs",
    "crates/weft-interp/tests/programs",
    "examples",
];
/// The quantum of both machines: no task yields at a back edge.
const QUANTUM: &str = "1000000000";
/// The time limit of one interpreter run.
const LIMIT: Duration = Duration::from_secs(60);
/// The reason for a program that the interpreter does not run.
const NOT_RUN: &str = "the interpreter does not run it (a body with no IR)";

/// What the Lean machine says about a program.
#[derive(Debug, PartialEq, Eq)]
pub enum LeanEnd {
    /// The program is out of the fragment of the Lean machine, for a reason.
    Out(String),
    /// UB on a program that the checker accepts: an error.
    UbAccepted,
    /// Compare the runs. `ub` is true for UB on a rejected program.
    Compare {
        /// UB on a rejected program.
        ub: bool,
    },
}

/// Classifies the `status:` line of the Lean machine (`status` without the
/// prefix, empty if there is none).
pub fn lean_end(status: &str, checked: bool) -> LeanEnd {
    if status == "fuel" {
        return LeanEnd::Out("fuel".to_owned());
    }
    if status.starts_with("unsupported") {
        let r = status.strip_prefix("unsupported ").unwrap_or(status);
        return LeanEnd::Out(r.to_owned());
    }
    if status.starts_with("ub") {
        if checked {
            return LeanEnd::UbAccepted;
        }
        return LeanEnd::Compare { ub: true };
    }
    LeanEnd::Compare { ub: false }
}

/// The first `status: ` line of the stderr of the Lean machine.
pub fn status_line(stderr: &str) -> String {
    stderr
        .lines()
        .find_map(|l| l.strip_prefix("status: "))
        .unwrap_or_default()
        .to_owned()
}

/// Whether `lean` is the first lines of `rust`: the lines of `lean` (each
/// with its line end) are the start of `rust`.
pub fn is_prefix(lean: &str, rust: &str) -> bool {
    let n = lean.matches('\n').count();
    let mut end = 0;
    for (i, _) in rust.match_indices('\n').take(n) {
        end = i + 1;
    }
    if rust.matches('\n').count() < n {
        end = rust.len();
    }
    rust[..end] == *lean
}

/// Whether the two runs are the same.
pub fn same(
    lean_out: &str,
    lean_status: &str,
    rust_out: &str,
    rust_code: i32,
    ub_rejected: bool,
) -> bool {
    // After UB on a rejected program the language gives no meaning, so the
    // interpreter can print more (`<dangling>`): the lines of the Lean
    // machine must be the first lines of the interpreter.
    if ub_rejected && is_prefix(lean_out, rust_out) {
        return true;
    }
    lean_out == rust_out && (lean_status == "ok") == (rust_code == 0)
}

/// The program to run for corpus file `f`: the main file of a package runs as
/// the package (its directory).
pub fn program_of(root: &Path, f: &str) -> String {
    if let Some(pkg) = f.strip_suffix("/src/main.wf") {
        if root.join(pkg).join("weft.toml").is_file() {
            return pkg.to_owned();
        }
    }
    f.to_owned()
}

/// The counts of a run of the test.
#[derive(Debug, Default)]
pub struct Counts {
    total: usize,
    rejected: usize,
    same: usize,
    differ: usize,
    ubs: usize,
    ub_rejected: usize,
    why: BTreeMap<String, usize>,
}

impl Counts {
    /// The summary lines.
    pub fn summary(&self) -> Vec<String> {
        let mut out = vec![
            format!(
                "programs with main: {}; rejected by the checker: {}",
                self.total, self.rejected
            ),
            format!(
                "compared: {}; same: {}; different: {}; ub on accepted programs: {}; ub on rejected programs: {}",
                self.same + self.differ,
                self.same,
                self.differ,
                self.ubs,
                self.ub_rejected
            ),
            "out of the fragment of the Lean machine:".to_owned(),
        ];
        let mut why: Vec<(&String, &usize)> = self.why.iter().collect();
        why.sort_by(|a, b| b.1.cmp(a.1).then(b.0.cmp(a.0)));
        out.extend(why.into_iter().map(|(r, n)| format!("  {n}  {r}")));
        out
    }

    /// Whether the test passes.
    pub const fn passed(&self) -> bool {
        self.differ == 0 && self.ubs == 0
    }
}

/// The interpreter run: stdout, stderr and the exit code (124 after the time
/// limit).
fn run_weft(
    tools: &Tools,
    root: &Path,
    program: &str,
    seed: &str,
    checked: bool,
) -> Result<(String, String, i32)> {
    let mut cmd = tools.weft(root).args([
        "run",
        "--seed",
        seed,
        "--workers",
        "1",
        "--quantum",
        QUANTUM,
    ]);
    if !checked {
        cmd = cmd.arg("--unchecked");
    }
    match cmd.arg(program).timeout(LIMIT).output_raw() {
        Ok(out) => Ok((
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            out.status.code().unwrap_or(1),
        )),
        Err(err) => {
            let failure = err
                .downcast_ref::<sh::CommandError>()
                .filter(|e| e.timed_out())
                .context("weft run did not start")?;
            Ok((
                failure.stdout().unwrap_or_default().to_owned(),
                failure.stderr().unwrap_or_default().to_owned(),
                failure.code(),
            ))
        }
    }
}

/// Runs the test with scheduler seed `seed`.
pub fn run(root: &Path, seed: u64, verbose: bool) -> Result<()> {
    run_with(root, &Tools::build(root)?, seed, verbose)
}

/// [`run`] with built tools.
pub fn run_with(root: &Path, tools: &Tools, seed: u64, verbose: bool) -> Result<()> {
    let tmp = fs::temp_dir()?;
    let json = tmp.path().join("p.json");
    let seed = seed.to_string();
    let mut c = Counts::default();
    for f in text::files_below(root, &DIRS, ".wf")? {
        if !text::has_line_starting(&fs::read_string(root.join(&f))?, "fn main") {
            continue;
        }
        let f = program_of(root, &f);
        c.total += 1;
        let checked = tools.weft(root).args(["check", &f]).success()?;
        if !checked {
            c.rejected += 1;
        }
        let ir = tools.weft(root).args(["ir", "--json", &f]).output_raw()?;
        fs::write_bytes(&json, &ir.stdout)?;
        let lean = tools
            .weftir(root)
            .arg("run")
            .arg(&json)
            .args(["--seed", &seed, "--workers", "1", "--quantum", QUANTUM])
            .output_raw()?;
        let lean_out = String::from_utf8_lossy(&lean.stdout).into_owned();
        let status = status_line(&String::from_utf8_lossy(&lean.stderr));
        let ub = match lean_end(&status, checked) {
            LeanEnd::Out(r) => {
                *c.why.entry(r).or_default() += 1;
                if verbose {
                    println!("out   {f}: {status}");
                }
                continue;
            }
            LeanEnd::UbAccepted => {
                c.ubs += 1;
                println!("UB    {f}: {status}");
                continue;
            }
            LeanEnd::Compare { ub } => ub,
        };
        if ub {
            c.ub_rejected += 1;
        }
        let (rust_out, rust_err, code) = run_weft(tools, root, &f, &seed, checked)?;
        if text::has_line_starting(&rust_err, "error: not run:") {
            *c.why.entry(NOT_RUN.to_owned()).or_default() += 1;
            continue;
        }
        if same(&lean_out, &status, &rust_out, code, ub) {
            c.same += 1;
            if verbose {
                println!("same  {f} ({status})");
            }
        } else {
            c.differ += 1;
            println!("DIFF  {f}: lean {status}, weft exit {code}");
            for l in text::line_diff(&rust_out, &lean_out, 5) {
                println!("{l}");
            }
        }
    }
    for l in c.summary() {
        println!("{l}");
    }
    ensure!(
        c.passed(),
        "diff-run: {} programs differ, {} with UB on accepted programs",
        c.differ,
        c.ubs
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_ends_are_classified() {
        assert_eq!(
            lean_end("unsupported spawn", true),
            LeanEnd::Out("spawn".into())
        );
        assert_eq!(
            lean_end("unsupported", false),
            LeanEnd::Out("unsupported".into())
        );
        assert_eq!(lean_end("fuel", true), LeanEnd::Out("fuel".into()));
        assert_eq!(lean_end("ub dangling", true), LeanEnd::UbAccepted);
        assert_eq!(
            lean_end("ub dangling", false),
            LeanEnd::Compare { ub: true }
        );
        assert_eq!(lean_end("ok", true), LeanEnd::Compare { ub: false });
        assert_eq!(lean_end("", true), LeanEnd::Compare { ub: false });
    }

    #[test]
    fn the_status_line_is_the_first_one() {
        assert_eq!(status_line("x\nstatus: ok\nstatus: ub\n"), "ok");
        assert_eq!(status_line("nothing\n"), "");
    }

    #[test]
    fn prefixes_count_whole_lines() {
        assert!(is_prefix("a\nb\n", "a\nb\nc\n"));
        assert!(is_prefix("", "a\n"));
        assert!(!is_prefix("a\nx\n", "a\nb\nc\n"));
        assert!(!is_prefix("a\nb", "a\nb\nc\n"));
        assert!(is_prefix("a\n", "a\n"));
        assert!(!is_prefix("a\nb\n", "a\n"));
    }

    #[test]
    fn runs_are_the_same_by_lines_and_end() {
        assert!(same("1\n", "ok", "1\n", 0, false));
        assert!(!same("1\n", "ok", "1\n", 1, false));
        assert!(same("1\n", "stop", "1\n", 101, false));
        assert!(!same("1\n", "ok", "2\n", 0, false));
        assert!(same("1\n", "ub x", "1\n<dangling>\n", 0, true));
        assert!(!same("1\n", "ub x", "1\n<dangling>\n", 0, false));
    }

    #[test]
    fn a_package_runs_as_its_directory() -> Result<()> {
        let dir = fs::temp_dir()?;
        fs::write_with_parents(dir.path().join("p/weft.toml"), "")?;
        assert_eq!(program_of(dir.path(), "p/src/main.wf"), "p");
        assert_eq!(program_of(dir.path(), "q/src/main.wf"), "q/src/main.wf");
        assert_eq!(program_of(dir.path(), "a.wf"), "a.wf");
        Ok(())
    }

    #[test]
    fn the_summary_sorts_the_reasons_by_count() {
        let mut c = Counts {
            total: 5,
            same: 2,
            ..Counts::default()
        };
        c.why.insert("a".into(), 1);
        c.why.insert("b".into(), 3);
        let s = c.summary();
        assert_eq!(s[0], "programs with main: 5; rejected by the checker: 0");
        assert!(s[1].starts_with("compared: 2; same: 2"));
        assert_eq!(&s[3..], ["  3  b", "  1  a"]);
        assert!(c.passed());
        c.ubs = 1;
        assert!(!c.passed());
    }

    #[cfg(unix)]
    mod fake {
        use super::super::*;
        use crate::testkit::{fakes, tree};

        const GOOD: [(&str, &str); 6] = [
            ("tests/programs/same.wf", "fn main\n// RUST: hi\n// LEAN: hi\n"),
            ("tests/programs/out.wf", "fn main\n// STATUS: unsupported spawn\n"),
            ("tests/programs/notrun.wf", "fn main\n// NOTRUN\n"),
            ("tests/programs/nomain.wf", "x\n"),
            (
                "tests/programs/ub.wf",
                "fn main\nBAD\n// STATUS: ub dangling\n// LEAN: x\n// RUST: x\n// RUST: more\n// EXIT: 1\n",
            ),
            ("examples/p/src/main.wf", "fn main\n"),
        ];

        #[test]
        fn the_same_runs_pass() -> Result<()> {
            let f = fakes()?;
            let mut files = GOOD.to_vec();
            files.push(("examples/p/weft.toml", ""));
            let root = tree(&files)?;
            run_with(root.path(), &f.tools, 3, true)?;
            run_with(root.path(), &f.tools, 0, false)
        }

        #[test]
        fn a_difference_or_ub_fails() -> Result<()> {
            let f = fakes()?;
            for extra in [
                (
                    "tests/programs/diff.wf",
                    "fn main\n// RUST: a\n// LEAN: b\n",
                ),
                ("tests/programs/ub2.wf", "fn main\n// STATUS: ub x\n"),
            ] {
                let mut files = GOOD.to_vec();
                files.push(extra);
                let root = tree(&files)?;
                let err = run_with(root.path(), &f.tools, 0, false)
                    .err()
                    .context("no error")?;
                assert!(err.to_string().starts_with("diff-run: "), "{err}");
            }
            Ok(())
        }
    }
}
