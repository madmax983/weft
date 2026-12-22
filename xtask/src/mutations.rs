//! The mutation tests of the proofs (ADR 0008, ADR 0018).
//!
//! Each mutation is a script `NAME.py` in the `mutations` directory of a proof
//! crate (a name that starts with `_` is a helper). Its first line is
//! `# DESC: <what it changes>`. Its second line can be `# EXPECT: <text>`:
//!
//! - for a Verus crate, the result in the README of the crate
//!   (`N verified, M errors`; Verus writes `1 errors`, the check compares the
//!   numbers);
//! - for Lean, a text that the output of the check must hold.
//!
//! For Lean, the third line can be `# ENV: NAME=VALUE` for the check. The
//! script changes a copy of the sources. The task copies the sources to a
//! temporary directory, applies one mutation with `python3`, and runs the
//! check there. A row passes only if the check fails as expected.

use std::path::{Path, PathBuf};

use smop::prelude::*;

use crate::copies;
use crate::text;
use crate::verus::{ProofCrate, Verus};

/// The header of a mutation script.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Header {
    /// What the mutation changes.
    pub desc: String,
    /// The expected result (empty if none).
    pub want: String,
    /// An environment variable for the check.
    pub env: Option<(String, String)>,
}

/// Reads the header of a mutation script.
pub fn header(src: &str) -> Header {
    let mut lines = src.lines();
    let mut take = |prefix: &str| {
        lines
            .next()
            .and_then(|l| l.strip_prefix(prefix))
            .unwrap_or_default()
            .to_owned()
    };
    let desc = take("# DESC: ");
    let want = take("# EXPECT: ");
    let env = take("# ENV: ");
    let env = env
        .split_once('=')
        .map(|(k, v)| (k.to_owned(), v.to_owned()));
    Header { desc, want, env }
}

/// The mutations to run: `given`, or each script of `dir` that is not a
/// helper, sorted.
pub fn names(dir: &Path, given: &[String]) -> Result<Vec<String>> {
    if !given.is_empty() {
        return Ok(given.to_vec());
    }
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir).with_context(|| format!("read {}", dir.display()))? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        if let Some(n) = name.strip_suffix(".py") {
            if !n.starts_with('_') {
                out.push(n.to_owned());
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Copies the tree `from` to `to`, without the top entries in `skip`. Keeps
/// the times of change of the files, so that a build in the copy uses the
/// build of `from` (best effort).
pub fn copy_tree(from: &Path, to: &Path, skip: &[&str]) -> Result<()> {
    std::fs::create_dir_all(to).with_context(|| format!("create {}", to.display()))?;
    for entry in std::fs::read_dir(from).with_context(|| format!("read {}", from.display()))? {
        let entry = entry?;
        let name = entry.file_name();
        if skip.iter().any(|s| name == *s) {
            continue;
        }
        let (src, dst) = (entry.path(), to.join(&name));
        let meta = std::fs::metadata(&src)?;
        if meta.is_dir() {
            copy_tree(&src, &dst, &[])?;
        } else {
            std::fs::copy(&src, &dst).with_context(|| format!("copy {}", src.display()))?;
            if let (Ok(time), Ok(file)) = (
                meta.modified(),
                std::fs::File::options().write(true).open(&dst),
            ) {
                // A file with no write right keeps the time of the copy.
                let _ = file.set_modified(time);
            }
        }
    }
    Ok(())
}

/// Applies mutation `script` to the copy `dir`. Gives the log of a patch that
/// does not apply.
fn patch(script: &Path, dir: &Path) -> Result<Option<String>> {
    let got = sh::cmd("python3")
        .args(["-I", "-B"])
        .arg(script)
        .arg(dir)
        .capture()?;
    Ok((!got.success()).then(|| format!("{}{}", got.stdout(), got.stderr())))
}

/// The output of a finished command: stdout, then stderr.
fn both(c: &sh::Captured) -> String {
    format!("{}{}", c.stdout(), c.stderr())
}

/// The counts of a mutation run.
#[derive(Debug, Default)]
struct Tally {
    caught: usize,
    bad: usize,
}

impl Tally {
    fn finish(&self, what: &str) -> Result<()> {
        println!("mutations: {} caught, {} {what}", self.caught, self.bad);
        ensure!(self.bad == 0, "{} mutations {what}", self.bad);
        Ok(())
    }
}

/// `cargo xtask lean-mutations`: the mutation rows of `proofs/lean`. A row
/// passes only if `cargo xtask lean-verify` fails on the copy and its output
/// has the expected text.
pub fn lean(root: &Path, given: &[String]) -> Result<()> {
    lean_with(root, given, &std::env::current_exe()?)
}

/// [`lean`] with the program `exe` that has the task `lean-verify`.
pub fn lean_with(root: &Path, given: &[String], exe: &Path) -> Result<()> {
    let proj = root.join("proofs/lean");
    let here = proj.join("mutations");
    let work = fs::temp_dir()?;
    let mut t = Tally::default();
    for n in names(&here, given)? {
        let script = here.join(format!("{n}.py"));
        let h = header(&fs::read_string(&script)?);
        let d = work.path().join(&n);
        // Copy the sources and the build of the base, so that a row rebuilds
        // only the files that it changes.
        copy_tree(&proj, &d, &["mutations"])?;
        if let Some(log) = patch(&script, &d)? {
            println!("{n}: PATCH DOES NOT APPLY: {log}");
            t.bad += 1;
            remove_row(&d)?;
            continue;
        }
        let mut cmd = sh::cmd(exe)
            .arg("lean-verify")
            .arg("--dir")
            .arg(&d)
            .dir(root);
        if let Some((k, v)) = &h.env {
            cmd = cmd.env(k, v);
        }
        let got = cmd.capture()?;
        let out = both(&got);
        if !got.success() && out.contains(&h.want) {
            println!("{n}: caught ({})", h.desc);
            t.caught += 1;
        } else {
            println!(
                "{n}: NOT CAUGHT ({}): exit {}, want \"{}\"",
                h.desc,
                got.code(),
                h.want
            );
            println!("{}", text::tail(&out, 20));
            t.bad += 1;
        }
        remove_row(&d)?;
    }
    t.finish("not caught")
}

/// Removes the copy of the tree of one row. Each copy holds the whole Lean
/// build, so the copies of all rows do not fit on the disk of a CI runner.
fn remove_row(d: &Path) -> Result<()> {
    std::fs::remove_dir_all(d).with_context(|| format!("remove {}", d.display()))
}

/// The first `N verified, M errors` of a Verus log, and `M`.
pub fn verus_result(log: &str) -> Result<Option<(String, u32)>> {
    let re = re::compile(r"([0-9]+) verified, ([0-9]+) errors?")?;
    Ok(re
        .captures(log)
        .map(|c| (c[0].to_owned(), c[2].parse().unwrap_or(0))))
}

/// The text before the last `error`, as `${s%error*}` in a shell.
pub fn before_error(s: &str) -> &str {
    s.rfind("error").map_or(s, |i| &s[..i])
}

/// The function that holds the first location of each error of a Verus log,
/// with its file (relative to the crate copy `dir`).
pub fn where_errors(dir: &Path, log: &str) -> Result<String> {
    let at = re::compile(r"^\s*--> (\S+):(\d+):\d+")?;
    let fn_re = re::compile(r"\bfn\s+(\w+)")?;
    let mut names: Vec<String> = Vec::new();
    let mut want = false;
    for line in log.lines() {
        if line.starts_with("error") {
            want = true;
            continue;
        }
        let Some(c) = at.captures(line) else { continue };
        if !want {
            continue;
        }
        want = false;
        let (path, num) = (&c[1], c[2].parse::<usize>().unwrap_or(0));
        let Ok(src) = fs::read_string(dir.join(path)) else {
            continue;
        };
        let lines: Vec<&str> = src.lines().take(num).collect();
        let f = lines
            .iter()
            .rev()
            .find_map(|l| fn_re.captures(l).map(|m| m[1].to_owned()))
            .unwrap_or_else(|| "?".to_owned());
        let name = format!("{f} ({})", path.strip_prefix("src/").unwrap_or(path));
        if !names.contains(&name) {
            names.push(name);
        }
    }
    Ok(if names.is_empty() {
        "no location".to_owned()
    } else {
        names.join(", ")
    })
}

/// The files where the link fails: each location of an error of the log,
/// relative to the root, with its count. A location of a `note` or a
/// `warning` (for example the triggers that Verus chose) does not count: the
/// link has such notes also when it verifies.
pub fn link_where(log: &str) -> Result<String> {
    let at = re::compile(r"^ *--> (.*?)(:[0-9]+:[0-9]+)?$")?;
    let mut in_error = false;
    let mut paths: Vec<String> = log
        .lines()
        .filter(|l| {
            if l.starts_with("error") {
                in_error = true;
            } else if l.starts_with("note") || l.starts_with("warning") {
                in_error = false;
            }
            in_error
        })
        .filter_map(|l| at.captures(l))
        .map(|c| {
            let p = &c[1];
            p.strip_prefix("src/../../../").map_or_else(
                || {
                    p.strip_prefix("src/../../").map_or_else(
                        || {
                            p.strip_prefix("src/")
                                .map_or_else(|| p.to_owned(), |r| format!("proofs/link/src/{r}"))
                        },
                        |r| format!("proofs/{r}"),
                    )
                },
                str::to_owned,
            )
        })
        .collect();
    paths.sort();
    let mut parts = Vec::new();
    let mut i = 0;
    while i < paths.len() {
        let n = paths[i..].iter().take_while(|p| **p == paths[i]).count();
        parts.push(format!("{} ({n}) ", paths[i]));
        i += n;
    }
    if parts.is_empty() {
        let first = log.lines().find(|l| l.starts_with("FAIL"));
        return Ok(first.unwrap_or_default().to_owned());
    }
    Ok(parts.concat())
}

/// How a Verus mutation row ends.
#[derive(Debug, PartialEq, Eq)]
pub enum Row {
    /// Verus gives the expected errors.
    Caught(String),
    /// Verus fails with no error count.
    NoResult,
    /// Verus gives another result than the README.
    NotAsDocumented(String),
}

/// Judges the log of a failed Verus run against the expected result.
pub fn judge(log: &str, want: &str) -> Result<Row> {
    let Some((result, errors)) = verus_result(log)? else {
        return Ok(Row::NoResult);
    };
    if errors == 0 {
        return Ok(Row::NoResult);
    }
    if !want.is_empty() && before_error(&result) != before_error(want) {
        return Ok(Row::NotAsDocumented(result));
    }
    Ok(Row::Caught(result))
}

/// `cargo xtask verus-mutations CRATE`: the mutation rows of a Verus proof
/// crate. For the link, the task also verifies `crates/weft-verified` alone on
/// the copy: "link only" means that it still verifies, so only the link finds
/// the change.
pub fn verus(root: &Path, verus: &Verus, krate: ProofCrate, given: &[String]) -> Result<()> {
    let crate_dir = root.join("proofs").join(krate.name());
    let here = crate_dir.join("mutations");
    let work = fs::temp_dir()?;
    let mut t = Tally::default();
    for n in names(&here, given)? {
        let script = here.join(format!("{n}.py"));
        let h = header(&fs::read_string(&script)?);
        let d = work.path().join(&n);
        let row = if krate == ProofCrate::Link {
            link_row(root, verus, &script, &d, &n, &h)?
        } else {
            crate_row(&crate_dir, verus, &script, &d, &n, &h)?
        };
        if row {
            t.caught += 1;
        } else {
            t.bad += 1;
        }
    }
    t.finish("not caught or not applied")
}

/// One row of `borrowing` or `effects`. Gives whether it passes.
fn crate_row(
    crate_dir: &Path,
    verus: &Verus,
    script: &Path,
    d: &Path,
    n: &str,
    h: &Header,
) -> Result<bool> {
    copy_tree(crate_dir, d, &["mutations"])?;
    if let Some(log) = patch(script, d)? {
        println!("{n}: PATCH DOES NOT APPLY: {log}");
        return Ok(false);
    }
    let got = verus.lib("src/lib.rs", &[]).dir(d).capture()?;
    let desc = &h.desc;
    if got.success() {
        println!("{n}: NOT CAUGHT ({desc})");
        return Ok(false);
    }
    let log = both(&got);
    let at = where_errors(d, &log)?;
    Ok(match judge(&log, &h.want)? {
        Row::NoResult => {
            let end = text::tail(&log, 3).replace('\n', " ");
            println!("{n}: NO RESULT ({desc}): Verus fails, but gives no error count: {end}");
            false
        }
        Row::NotAsDocumented(result) => {
            println!(
                "{n}: caught, but NOT AS DOCUMENTED ({desc}): {result}, expected {}. Fails in: {at}",
                h.want
            );
            false
        }
        Row::Caught(result) => {
            println!("{n}: caught ({desc}): {result}. Fails in: {at}");
            true
        }
    })
}

/// Copies the sources that a link mutation can change to `d`: the proof
/// crates and the exec core, not the Lean proofs.
fn link_copy(root: &Path, d: &Path) -> Result<()> {
    copy_tree(&root.join("proofs"), &d.join("proofs"), &["lean"])?;
    copy_tree(
        &root.join("crates/weft-verified"),
        &d.join("crates/weft-verified"),
        &[],
    )
}

/// Copies the sources that a mutation of `krate` can change to `d`, as the
/// runner of the mutation table does.
fn crate_copy(root: &Path, krate: ProofCrate, d: &Path) -> Result<()> {
    if krate == ProofCrate::Link {
        link_copy(root, d)
    } else {
        copy_tree(&root.join("proofs").join(krate.name()), d, &["mutations"])
    }
}

/// One row of `link`. Gives whether it passes.
fn link_row(
    root: &Path,
    verus: &Verus,
    script: &Path,
    d: &Path,
    n: &str,
    h: &Header,
) -> Result<bool> {
    link_copy(root, d)?;
    if let Some(log) = patch(script, d)? {
        println!("{n}: PATCH DOES NOT APPLY: {log}");
        return Ok(false);
    }
    let core = verus
        .lib("crates/weft-verified/src/lib.rs", &[])
        .dir(d)
        .success()?;
    let only = if core {
        "link only"
    } else {
        "weft-verified fails too"
    };
    let link: PathBuf = d.join("proofs/link");
    let report = copies::check(&link)?;
    let log = if report.failures.is_empty() {
        let got = verus.lib("src/lib.rs", &[]).dir(&link).capture()?;
        if got.success() {
            println!("{n}: NOT CAUGHT ({})", h.desc);
            return Ok(false);
        }
        both(&got)
    } else {
        report.failures.join("\n")
    };
    println!("{n}: caught, {only}. Fails at: {}", link_where(&log)?);
    Ok(true)
}

/// Gives whether the trees `a` and `b` have the same files with the same
/// contents.
pub fn same_tree(a: &Path, b: &Path) -> Result<bool> {
    let list = |d: &Path| -> Result<Vec<(std::ffi::OsString, bool)>> {
        let mut out = Vec::new();
        for entry in std::fs::read_dir(d).with_context(|| format!("read {}", d.display()))? {
            let entry = entry?;
            out.push((entry.file_name(), entry.file_type()?.is_dir()));
        }
        out.sort();
        Ok(out)
    };
    let (la, lb) = (list(a)?, list(b)?);
    if la != lb {
        return Ok(false);
    }
    for (name, dir) in la {
        let (x, y) = (a.join(&name), b.join(&name));
        let same = if dir {
            same_tree(&x, &y)?
        } else {
            std::fs::read(&x).with_context(|| format!("read {}", x.display()))?
                == std::fs::read(&y).with_context(|| format!("read {}", y.display()))?
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `cargo xtask mutation-patches`: applies each mutation of each Verus proof
/// crate to a copy of the sources, with no Verus. A row passes only if the
/// patch applies and changes the copy. A refactor can remove the text that
/// a mutation looks for; then the mutation tests nothing. This task finds
/// such a mutation in seconds, but it does not show that Verus catches the
/// mutation (`verus-mutations` does that).
pub fn patches(root: &Path) -> Result<()> {
    let work = fs::temp_dir()?;
    let mut t = Tally::default();
    for krate in ProofCrate::ALL {
        let here = root.join("proofs").join(krate.name()).join("mutations");
        // One clean copy for each crate, to compare against.
        let base = work.path().join(krate.name());
        crate_copy(root, krate, &base)?;
        for n in names(&here, &[])? {
            let script = here.join(format!("{n}.py"));
            let d = work.path().join("row");
            crate_copy(root, krate, &d)?;
            let name = format!("{}/{n}", krate.name());
            if let Some(log) = patch(&script, &d)? {
                println!("{name}: PATCH DOES NOT APPLY: {}", log.trim_end());
                t.bad += 1;
            } else if same_tree(&base, &d)? {
                println!("{name}: PATCH CHANGES NOTHING");
                t.bad += 1;
            } else {
                t.caught += 1;
            }
            std::fs::remove_dir_all(&d).with_context(|| format!("remove {}", d.display()))?;
        }
    }
    println!(
        "mutation patches: {} apply, {} do not apply or change nothing",
        t.caught, t.bad
    );
    ensure!(
        t.bad == 0,
        "{} mutation patches do not apply or change nothing",
        t.bad
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headers_are_read() {
        let h = header("# DESC: drop a check\n# EXPECT: 200 verified, 1 error\nimport sys\n");
        assert_eq!(h.desc, "drop a check");
        assert_eq!(h.want, "200 verified, 1 error");
        assert_eq!(h.env, None);
        let h = header("# DESC: x\n# EXPECT: y\n# ENV: WEFT_LEAN_NO_SCAN=1\n");
        assert_eq!(h.env, Some(("WEFT_LEAN_NO_SCAN".into(), "1".into())));
        assert_eq!(header("import sys\n"), Header::default());
    }

    #[test]
    fn names_skip_helpers() -> Result<()> {
        let dir = fs::temp_dir()?;
        for f in ["b.py", "a.py", "_lib.py", "notes.md"] {
            fs::write_string(dir.path().join(f), "")?;
        }
        assert_eq!(names(dir.path(), &[])?, vec!["a", "b"]);
        assert_eq!(names(dir.path(), &["z".into()])?, vec!["z"]);
        Ok(())
    }

    #[test]
    fn copy_tree_skips_top_entries_and_keeps_times() -> Result<()> {
        let dir = fs::temp_dir()?;
        let from = dir.path().join("from");
        fs::write_with_parents(from.join("a/b.txt"), "b")?;
        fs::write_with_parents(from.join("mutations/m.py"), "m")?;
        fs::write_with_parents(from.join("x/mutations/k"), "k")?;
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
        std::fs::File::options()
            .write(true)
            .open(from.join("a/b.txt"))?
            .set_modified(old)?;
        let to = dir.path().join("to");
        copy_tree(&from, &to, &["mutations"])?;
        assert_eq!(fs::read_string(to.join("a/b.txt"))?, "b");
        assert!(!to.join("mutations").exists());
        assert!(to.join("x/mutations/k").exists());
        assert_eq!(std::fs::metadata(to.join("a/b.txt"))?.modified()?, old);
        Ok(())
    }

    #[test]
    fn patch_reports_a_script_that_fails() -> Result<()> {
        let dir = fs::temp_dir()?;
        let ok = dir.path().join("ok.py");
        fs::write_string(
            &ok,
            "import sys, pathlib\npathlib.Path(sys.argv[1], 'f').write_text('x')\n",
        )?;
        assert_eq!(patch(&ok, dir.path())?, None);
        assert_eq!(fs::read_string(dir.path().join("f"))?, "x");
        let bad = dir.path().join("bad.py");
        fs::write_string(&bad, "import sys\nprint('no match')\nsys.exit(1)\n")?;
        assert_eq!(patch(&bad, dir.path())?.as_deref(), Some("no match\n"));
        Ok(())
    }

    #[test]
    fn verus_rows_are_judged() -> Result<()> {
        let log = "error: assertion failed\nverification results:: 199 verified, 2 errors\n";
        assert_eq!(
            judge(log, "199 verified, 2 errors")?,
            Row::Caught("199 verified, 2 errors".into())
        );
        assert_eq!(
            judge(log, "")?,
            Row::Caught("199 verified, 2 errors".into())
        );
        assert_eq!(
            judge(log, "200 verified, 1 error")?,
            Row::NotAsDocumented("199 verified, 2 errors".into())
        );
        let one = "200 verified, 1 errors";
        assert_eq!(
            judge(one, "200 verified, 1 error")?,
            Row::Caught(one.into())
        );
        assert_eq!(judge("error: build failed", "")?, Row::NoResult);
        assert_eq!(judge("5 verified, 0 errors", "")?, Row::NoResult);
        Ok(())
    }

    #[test]
    fn before_error_cuts_at_the_last_error() {
        assert_eq!(before_error("200 verified, 1 errors"), "200 verified, 1 ");
        assert_eq!(before_error("no e"), "no e");
    }

    #[test]
    fn where_errors_names_the_functions() -> Result<()> {
        let dir = fs::temp_dir()?;
        fs::write_with_parents(
            dir.path().join("src/model.rs"),
            "proof fn lemma_a() {\n    assert(x);\n}\nfn b() {}\n",
        )?;
        let log = "error: assertion failed\n  --> src/model.rs:2:5\n  --> src/model.rs:4:1\nerror: again\n  --> src/model.rs:2:9\nerror: gone\n --> src/gone.rs:1:1\n";
        assert_eq!(where_errors(dir.path(), log)?, "lemma_a (model.rs)");
        assert_eq!(
            where_errors(dir.path(), "note\n --> src/model.rs:2:1\n")?,
            "no location"
        );
        Ok(())
    }

    #[test]
    fn link_where_counts_the_files() -> Result<()> {
        let log = "error: x\n   --> src/../../../crates/weft-verified/src/ir_wf.rs:10:5\n --> src/../../borrowing/src/model.rs:3:1\n --> src/lib.rs:1:1\n   --> src/../../../crates/weft-verified/src/ir_wf.rs:11:5\n";
        assert_eq!(
            link_where(log)?,
            "crates/weft-verified/src/ir_wf.rs (2) proofs/borrowing/src/model.rs (1) proofs/link/src/lib.rs (1) "
        );
        assert_eq!(link_where("FAIL: a\nFAIL: b\n")?, "FAIL: a");
        let notes = "note: automatically chose triggers\n --> src/a.rs:1:1\nerror: x\n --> src/b.rs:2:2\nwarning: w\n --> src/c.rs:3:3\n";
        assert_eq!(link_where(notes)?, "proofs/link/src/b.rs (1) ");
        Ok(())
    }

    #[test]
    fn same_tree_sees_each_change() -> Result<()> {
        let dir = fs::temp_dir()?;
        let (a, b) = (dir.path().join("a"), dir.path().join("b"));
        for d in [&a, &b] {
            fs::write_with_parents(d.join("src/x.rs"), "x")?;
        }
        assert!(same_tree(&a, &b)?);
        fs::write_string(b.join("src/x.rs"), "y")?;
        assert!(!same_tree(&a, &b)?);
        fs::write_string(b.join("src/x.rs"), "x")?;
        fs::write_string(b.join("src/new.rs"), "")?;
        assert!(!same_tree(&a, &b)?);
        Ok(())
    }

    #[cfg(unix)]
    mod fake {
        use super::super::*;
        use crate::testkit::{fakes, link_tree, script, tree};

        /// A patch that appends `text` to `file` of the copy.
        fn append(file: &str, text: &str) -> String {
            format!("import sys, pathlib\np = pathlib.Path(sys.argv[1], '{file}')\np.write_text(p.read_text() + '{text}')\n")
        }

        #[test]
        fn lean_rows_are_judged() -> Result<()> {
            let root = tree(&[
                ("proofs/lean/Weft.lean", ""),
                ("proofs/lean/mutations/m1.py", "# DESC: break\n# EXPECT: build failed\nimport sys, pathlib\npathlib.Path(sys.argv[1], 'BROKEN').write_text('')\n"),
                ("proofs/lean/mutations/m2.py", "# DESC: env\n# EXPECT: env seen\n# ENV: FAKE_FAIL=1\n"),
                ("proofs/lean/mutations/m3.py", "# DESC: nothing\n# EXPECT: build failed\n"),
                ("proofs/lean/mutations/m4.py", "# DESC: no patch\nimport sys\nsys.exit(1)\n"),
            ])?;
            let check = script(
                root.path(),
                "check",
                "if [ \"$(ls \"$(dirname \"$3\")\" | wc -l)\" -ne 1 ]; then echo 'copy of an earlier row left'; exit 1; fi\nif [ -e \"$3/BROKEN\" ]; then echo 'error: build failed'; exit 1; fi\nif [ \"$FAKE_FAIL\" = 1 ]; then echo 'env seen' >&2; exit 1; fi\n",
            )?;
            lean_with(root.path(), &["m1".into(), "m2".into()], &check)?;
            let err = lean_with(root.path(), &[], &check)
                .err()
                .context("no error")?;
            assert_eq!(err.to_string(), "2 mutations not caught");
            Ok(())
        }

        #[test]
        fn verus_crate_rows_are_judged() -> Result<()> {
            let f = fakes()?;
            let lib = "src/lib.rs";
            let root = tree(&[
                ("proofs/borrowing/src/lib.rs", "fn a() {}\nfn b() {}\n"),
                ("proofs/borrowing/mutations/_helper.py", ""),
                (
                    "proofs/borrowing/mutations/x1.py",
                    &format!(
                        "# DESC: one\n# EXPECT: 9 verified, 1 error\n{}",
                        append(lib, "MUTANT")
                    ),
                ),
                (
                    "proofs/borrowing/mutations/x2.py",
                    &format!(
                        "# DESC: two\n# EXPECT: 8 verified, 2 errors\n{}",
                        append(lib, "MUTANT")
                    ),
                ),
                ("proofs/borrowing/mutations/x3.py", "# DESC: none\n"),
                (
                    "proofs/borrowing/mutations/x4.py",
                    &format!("# DESC: build\n{}", append(lib, "NORESULT")),
                ),
                (
                    "proofs/borrowing/mutations/x5.py",
                    "import sys\nsys.exit(2)\n",
                ),
            ])?;
            let v = Verus::at(&f.verus);
            verus(root.path(), &v, ProofCrate::Borrowing, &["x1".into()])?;
            let err = verus(root.path(), &v, ProofCrate::Borrowing, &[])
                .err()
                .context("no error")?;
            assert_eq!(err.to_string(), "4 mutations not caught or not applied");
            Ok(())
        }

        #[test]
        fn patches_that_fail_or_change_nothing_are_found() -> Result<()> {
            let good = "# DESC: ok\nimport sys, pathlib\np = pathlib.Path(sys.argv[1], 'src/lib.rs')\np.write_text(p.read_text() + 'x')\n";
            let root = tree(&[
                ("proofs/borrowing/mutations/b1.py", good),
                ("proofs/borrowing/mutations/_lib.py", ""),
                ("proofs/effects/mutations/e1.py", good),
                (
                    "proofs/link/mutations/l1.py",
                    &append("crates/weft-verified/src/places.rs", "// MUTANT"),
                ),
            ])?;
            link_tree(root.path())?;
            patches(root.path())?;
            fs::write_string(
                root.path().join("proofs/effects/mutations/e2.py"),
                "# DESC: nothing\n",
            )?;
            fs::write_string(
                root.path().join("proofs/link/mutations/l2.py"),
                "import sys\nsys.exit(1)\n",
            )?;
            let err = patches(root.path()).err().context("no error")?;
            assert_eq!(
                err.to_string(),
                "2 mutation patches do not apply or change nothing"
            );
            Ok(())
        }

        #[test]
        fn verus_link_rows_are_judged() -> Result<()> {
            let f = fakes()?;
            let root = tree(&[
                (
                    "proofs/link/mutations/l1.py",
                    &format!(
                        "# DESC: link\n{}",
                        append("proofs/link/src/lib.rs", "// MUTANT")
                    ),
                ),
                (
                    "proofs/link/mutations/l2.py",
                    &format!(
                        "# DESC: includes\n{}",
                        append("proofs/link/INCLUDES", "x.rs")
                    ),
                ),
                (
                    "proofs/link/mutations/l3.py",
                    &format!(
                        "# DESC: core\n{}{}",
                        append("crates/weft-verified/src/places.rs", "// MUTANT"),
                        append("proofs/link/src/lib.rs", "// MUTANT")
                    ),
                ),
                ("proofs/link/mutations/l4.py", "# DESC: none\n"),
                ("proofs/link/mutations/l5.py", "import sys\nsys.exit(1)\n"),
            ])?;
            link_tree(root.path())?;
            let v = Verus::at(&f.verus);
            verus(
                root.path(),
                &v,
                ProofCrate::Link,
                &["l1".into(), "l2".into(), "l3".into()],
            )?;
            let err = verus(root.path(), &v, ProofCrate::Link, &[])
                .err()
                .context("no error")?;
            assert_eq!(err.to_string(), "2 mutations not caught or not applied");
            Ok(())
        }
    }
}
