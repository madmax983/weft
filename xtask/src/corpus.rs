//! The checks of the corpus against the Lean model (Track M): `ir-corpus`,
//! `spec-agree` and `facts-of`. They give each corpus program to `weft` and
//! the result to `weftir`, the Lean program of `proofs/lean`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use smop::prelude::*;

use crate::{lean, text};

/// The corpus directories of `ir-corpus`, `spec-agree` and `facts-of`.
pub const CORPUS: [&str; 4] = [
    "tests/programs",
    "examples",
    "crates/weft-interp/tests",
    "crates/weft-sema/tests/ir_golden",
];

/// The programs `weft` (debug build) and `weftir` (Lean build).
pub struct Tools {
    /// `target/debug/weft`.
    pub weft: PathBuf,
    /// `proofs/lean/.lake/build/bin/weftir`.
    pub weftir: PathBuf,
}

impl Tools {
    /// Builds both programs.
    pub fn build(root: &Path) -> Result<Self> {
        Self::build_with(root, &lean::lake()?)
    }

    /// Builds both programs with the `lake` program `lake`.
    pub fn build_with(root: &Path, lake: &Path) -> Result<Self> {
        sh::cargo()
            .args(["build", "-q", "-p", "weft-cli"])
            .dir(root)
            .run()?;
        sh::cmd(lake)
            .args(["build", "-q", "weftir"])
            .dir(root.join("proofs/lean"))
            .run()?;
        let exe = std::env::consts::EXE_SUFFIX;
        Ok(Self {
            weft: root.join(format!("target/debug/weft{exe}")),
            weftir: root.join(format!("proofs/lean/.lake/build/bin/weftir{exe}")),
        })
    }

    /// A `weft` command in `root`.
    pub fn weft(&self, root: &Path) -> sh::CommandBuilder {
        sh::cmd(&self.weft).dir(root)
    }

    /// A `weftir` command in `root`.
    pub fn weftir(&self, root: &Path) -> sh::CommandBuilder {
        sh::cmd(&self.weftir).dir(root)
    }
}

/// The stdout of a command, whatever its exit code. A command that does not
/// start is an error.
pub fn stdout_of(cmd: sh::CommandBuilder) -> Result<String> {
    let out = cmd.output_raw()?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The lines of `typed-known.txt`: each known typing failure as
/// `FILE: body bN`, sorted, with no comment.
pub fn known_typed(list: &str) -> Vec<String> {
    let set: BTreeSet<String> = list
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| l.find('#').map_or(l, |i| l[..i].trim_end_matches(' ')))
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect();
    set.into_iter().collect()
}

/// The typing failures in the stderr of `weftir typed`, as `FILE: body bN`
/// (the file name without its directory), sorted.
pub fn found_typed(stderr: &str) -> Result<Vec<String>> {
    let re = re::compile(r"^.*/([^/]*\.json): body (b[0-9]*): .*")?;
    let set: BTreeSet<String> = stderr
        .lines()
        .filter_map(|l| re.captures(l))
        .map(|c| format!("{}: body {}", &c[1], &c[2]))
        .collect();
    Ok(set.into_iter().collect())
}

/// `cargo xtask ir-corpus`: read the IR of each corpus program into Lean
/// (stage M1).
///
/// For each corpus program, `weft ir --json` gives the IR to `weftir read`.
/// `weftir` checks that the Lean reader keeps each field (a round trip) and
/// that each body keeps the rules of `Weft.IR.Wf`. Then `weftir mutate` breaks
/// each program in small ways and checks that `Weft.IR.Wf` rejects each change.
/// A file that `weft` cannot load has no JSON form; the task counts it and
/// goes on. Then the checks of the later stages (M4-M6) run on the same JSON.
pub fn ir_corpus(root: &Path, why: bool) -> Result<()> {
    ir_corpus_with(root, &Tools::build(root)?, why)
}

/// [`ir_corpus`] with built tools.
pub fn ir_corpus_with(root: &Path, tools: &Tools, why: bool) -> Result<()> {
    let tmp = fs::temp_dir()?;
    let out = tmp.path();
    let files = text::files_below(root, &CORPUS, ".wf")?;
    let mut none = 0;
    let mut all = Vec::new();
    let mut accepted = Vec::new();
    let mut rejected = Vec::new();
    for f in &files {
        let j = out.join(format!("{}.json", text::flat_name(f)));
        // `weft ir` exits 1 for a builder bug report too; keep the JSON if it
        // has one.
        let json = stdout_of(tools.weft(root).args(["ir", "--json", f]))?;
        if json.is_empty() {
            none += 1;
            continue;
        }
        fs::write_string(&j, &json)?;
        if tools.weft(root).args(["check", f]).success()? {
            accepted.push(j.clone());
        } else {
            rejected.push(j.clone());
        }
        all.push(j);
    }
    all.sort();
    println!("corpus: {} files, {none} with no JSON form", files.len());

    let read = tools.weftir(root).arg("read").args(&all).capture()?;
    if !read.success() {
        for l in read.stdout().lines().filter(|l| !l.contains(": ok")) {
            println!("{l}");
        }
        bail!("weftir read failed");
    }
    let ok = read.stdout().lines().filter(|l| l.contains(": ok")).count();
    println!("weftir: {ok} files read with no loss and well formed (V1-V7, V10, V17)");
    tools.weftir(root).arg("mutate").args(&all).run()?;

    check_typed(root, tools, &all)?;
    check_init(root, tools, &accepted, &rejected)?;

    // The scalar fragment of stage M5 (`Weft.Safety.bodyFrag`): the bodies
    // where `step_at` holds. The count shows that the fragment is not empty.
    tools.weftir(root).arg("frag").args(&accepted).run()?;
    // The invalidation check of M6 part 1 (`Weft.Safety.invalOk`): each body
    // of the accepted programs passes it. A refusal is a precision gap of the
    // Lean check or a hole of the checker.
    tools.weftir(root).arg("refs").args(&accepted).run()?;
    if why {
        tools.weftir(root).arg("why").args(&accepted).run()?;
    }
    Ok(())
}

/// The value typing (stage M4, `Weft.IR.Typed`): each body passes, and each
/// mutant with a wrong local type fails. A known failure is a line of
/// `typed-known.txt` (`FILE: body bN`) with its issue. A known failure that
/// passes is an error too: the fix must remove its line. With no file, there
/// is no known failure.
fn check_typed(root: &Path, tools: &Tools, all: &[PathBuf]) -> Result<()> {
    let typed = tools.weftir(root).arg("typed").args(all).capture()?;
    println!("{}", text::tail(typed.stdout(), 1));
    let got = found_typed(typed.stderr())?;
    let known = root.join("proofs/lean/tools/typed-known.txt");
    let want = if known.is_file() {
        known_typed(&fs::read_string(&known)?)
    } else {
        Vec::new()
    };
    if want != got {
        for l in text::sorted_diff(&want, &got) {
            println!("{l}");
        }
        eprintln!("{}", typed.stderr());
        bail!("the typing failures differ from tools/typed-known.txt (- known, + found)");
    }
    println!(
        "typed: the known failures are the failures ({})",
        want.len()
    );
    Ok(())
}

/// The init analysis (stage M5, `Weft.IR.Init`): in each program that the
/// checker accepts, each body of the fragment (no partial move) passes. In the
/// programs that it rejects, the check finds some reads of a local with no
/// value (it is not vacuous).
fn check_init(
    root: &Path,
    tools: &Tools,
    accepted: &[PathBuf],
    rejected: &[PathBuf],
) -> Result<()> {
    let init = tools.weftir(root).arg("init").args(accepted).capture()?;
    if !init.success() {
        eprintln!("{}", init.stderr());
        bail!("a body of an accepted program reads a local with no value");
    }
    let bad = tools.weftir(root).arg("init").args(rejected).capture()?;
    let found = format!("{}\n{}", bad.stdout(), bad.stderr())
        .lines()
        .filter(|l| l.contains("no value"))
        .count();
    ensure!(
        found > 0,
        "the init check finds no read with no value in the rejected programs"
    );
    println!("init: in the rejected programs the check finds {found} bodies with a read of a local with no value");
    Ok(())
}

/// Runs `weft <args> FILE` on each corpus program and keeps the output that
/// has a line `// facts of`, in `dir` with the name that `name` gives.
fn collect_facts(
    root: &Path,
    tools: &Tools,
    args: &[&str],
    dir: &Path,
    name: impl Fn(usize, &str) -> String,
) -> Result<(usize, usize, Vec<PathBuf>)> {
    let files = text::files_below(root, &CORPUS, ".wf")?;
    let mut none = 0;
    let mut kept = Vec::new();
    for (i, f) in files.iter().enumerate() {
        let out = stdout_of(tools.weft(root).args(args).arg(f))?;
        // A program that does not parse or that the facts do not model has
        // no facts.
        if !text::has_line_starting(&out, "// facts of") {
            none += 1;
            continue;
        }
        let p = dir.join(name(i + 1, f));
        fs::write_string(&p, out)?;
        kept.push(p);
    }
    kept.sort();
    Ok((files.len(), none, kept))
}

/// `cargo xtask spec-agree`: the Lean Datalog evaluator against the spec
/// runner (stage M3).
///
/// For each corpus program, `weft facts --model` prints the facts of each body
/// and the tuples that `spec/weft.dl` derives on them. `weftir spec` runs the
/// Lean evaluator (proved to compute the stratified model,
/// `Weft.Spec.eval_correct`) with the generated rules (`Weft/Spec/Gen.lean`)
/// on the same facts, and compares each derived relation. The checker agrees
/// with the spec runner by the agreement tests of the corpus, so the three
/// agree.
pub fn spec_agree(root: &Path) -> Result<()> {
    spec_agree_with(root, &Tools::build(root)?)
}

/// [`spec_agree`] with built tools.
pub fn spec_agree_with(root: &Path, tools: &Tools) -> Result<()> {
    let tmp = fs::temp_dir()?;
    let (n, none, kept) = collect_facts(root, tools, &["facts", "--model"], tmp.path(), |i, _| {
        format!("{i}.facts")
    })?;
    println!("programs: {n}; with no facts: {none}");
    tools.weftir(root).arg("spec").args(&kept).run()
}

/// `cargo xtask facts-of`: `FactsOf` on the corpus (stage M4 part 2).
///
/// For each corpus program, `weft facts --frame` prints the IR that the facts
/// are of, and the facts and the frame of each component. `weftir factsof`
/// checks the templates of `Weft.Facts.FactsOf` on each component. It fails if
/// a requirement is missing, or if a program has requirements but the check
/// finds the loss of no fact of it.
pub fn facts_of(root: &Path) -> Result<()> {
    facts_of_with(root, &Tools::build(root)?)
}

/// [`facts_of`] with built tools.
pub fn facts_of_with(root: &Path, tools: &Tools) -> Result<()> {
    let tmp = fs::temp_dir()?;
    let (n, none, kept) = collect_facts(root, tools, &["facts", "--frame"], tmp.path(), |_, f| {
        format!("{}.frame", text::flat_name(f))
    })?;
    println!("programs: {n}; with no frame: {none}");
    tools.weftir(root).arg("factsof").args(&kept).run()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_typed_failures_drop_comments() {
        let list = "# head\na.json: body b1  # issue 9\n\nb.json: body b2\na.json: body b1\n   # only a comment\n";
        assert_eq!(
            known_typed(list),
            vec!["a.json: body b1", "b.json: body b2"]
        );
    }

    #[test]
    fn found_typed_failures_take_the_file_name() -> Result<()> {
        let err = "/tmp/x/tests_a.wf.json: body b3: wrong type\nnoise\n/tmp/x/tests_a.wf.json: body b3: again\n";
        assert_eq!(found_typed(err)?, vec!["tests_a.wf.json: body b3"]);
        Ok(())
    }

    #[test]
    fn stdout_of_keeps_the_output_of_a_failure() -> Result<()> {
        let out = stdout_of(sh::cmd("sh").args(["-c", "echo hi; exit 3"]))?;
        assert_eq!(out, "hi\n");
        assert!(stdout_of(sh::cmd("no-such-program-xtask")).is_err());
        Ok(())
    }

    #[test]
    fn the_corpus_has_programs() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let files = text::files_below(&root, &CORPUS, ".wf")?;
        assert!(files.len() > 100, "{}", files.len());
        assert!(files.iter().all(|f| !f.contains('\\')));
        Ok(())
    }

    #[cfg(unix)]
    mod fake {
        use super::super::*;
        use crate::testkit::{fakes, tree};

        const CORPUS_FILES: [(&str, &str); 4] = [
            ("tests/programs/a.wf", "fn main() {}\n"),
            ("tests/programs/b.wf", "BAD\nNOVALUE\n"),
            ("examples/c.wf", "NOJSON\n"),
            ("crates/weft-sema/tests/ir_golden/d.wf", "NOFACTS\n"),
        ];

        #[test]
        fn ir_corpus_passes_on_a_good_corpus() -> Result<()> {
            let f = fakes()?;
            let root = tree(&CORPUS_FILES)?;
            ir_corpus_with(root.path(), &f.tools, true)
        }

        fn err_of(files: &[(&str, &str)]) -> Result<String> {
            let f = fakes()?;
            let root = tree(files)?;
            let err = ir_corpus_with(root.path(), &f.tools, false)
                .err()
                .context("no error")?;
            Ok(err.to_string())
        }

        #[test]
        fn ir_corpus_finds_each_failure() -> Result<()> {
            let bad = |extra: (&'static str, &'static str)| {
                let mut v = CORPUS_FILES.to_vec();
                v.push(extra);
                v
            };
            assert_eq!(
                err_of(&bad(("examples/u.wf", "UNREAD\n")))?,
                "weftir read failed"
            );
            assert!(
                err_of(&bad(("examples/t.wf", "TYPEDBAD\n")))?.contains("typing failures differ")
            );
            assert!(
                err_of(&bad(("examples/v.wf", "NOVALUE\n")))?.contains("accepted program reads")
            );
            let none = [("tests/programs/a.wf", "fn main() {}\n")];
            assert!(err_of(&none)?.contains("finds no read with no value"));
            Ok(())
        }

        #[test]
        fn a_known_typing_failure_is_allowed() -> Result<()> {
            let f = fakes()?;
            let mut files = CORPUS_FILES.to_vec();
            files.push(("examples/t.wf", "TYPEDBAD\n"));
            files.push((
                "proofs/lean/tools/typed-known.txt",
                "# known\nexamples_t.wf.json: body b1  # issue 1\n",
            ));
            let root = tree(&files)?;
            ir_corpus_with(root.path(), &f.tools, false)
        }

        #[test]
        fn spec_agree_and_facts_of_run_on_the_facts() -> Result<()> {
            let f = fakes()?;
            let root = tree(&CORPUS_FILES)?;
            spec_agree_with(root.path(), &f.tools)?;
            facts_of_with(root.path(), &f.tools)
        }

        #[test]
        fn tools_build_needs_a_workspace() -> Result<()> {
            let f = fakes()?;
            let root = tree(&[])?;
            assert!(Tools::build_with(root.path(), &f.lake).is_err());
            Ok(())
        }
    }
}
