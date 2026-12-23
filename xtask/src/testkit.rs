//! Fake tools for the tests: small `sh` programs in place of `weft`,
//! `weftir`, `lake`, `verus` and the `lean-verify` task. A test gives the
//! fakes marker text in its files, and the fakes act on the markers.

use std::path::{Path, PathBuf};

use smop::prelude::*;

use crate::corpus::Tools;

/// Writes an executable `sh` program `name` in `dir` with the body `body`.
///
/// A child `sh` writes the file, not this process. The tests run in threads. If
/// this process has the file open for writing while another thread starts a
/// program, the new child also holds the open file for a short time. Then the
/// script does not start ("Text file busy").
pub fn script(dir: &Path, name: &str, body: &str) -> Result<PathBuf> {
    let p = dir.join(name);
    fs::create_dir_all(dir)?;
    let status = std::process::Command::new("sh")
        .args(["-c", r#"printf '%s' "$2" > "$1" && chmod 755 "$1""#, "sh"])
        .arg(&p)
        .arg(format!("#!/bin/sh\n{body}"))
        .status()?;
    ensure!(status.success(), "cannot write {}", p.display());
    Ok(p)
}

/// The fake `weft`.
///
/// - `check F`: fails if `F` has `BAD`.
/// - `ir --json F`: prints `F` (the fake IR is the source), or nothing and
///   fails if `F` has `NOJSON`.
/// - `facts --model|--frame F`: prints `// facts of F` if `F` has no
///   `NOFACTS`.
/// - `run ... F`: prints the lines `// RUST: X` of `F` as `X`. The exit code
///   is the number of `// EXIT: N` (default 0). `NOTRUN` gives
///   `error: not run:`.
const WEFT: &str = r#"cmd=$1; shift
for a; do f=$a; done
case "$cmd" in
  check) if grep -q BAD "$f" 2>/dev/null; then exit 1; fi; exit 0 ;;
  ir) if grep -q NOJSON "$f"; then echo oops >&2; exit 1; fi; cat "$f" ;;
  facts) grep -q NOFACTS "$f" || echo "// facts of $f" ;;
  run)
    if grep -q NOTRUN "$f" 2>/dev/null; then echo "error: not run: no IR" >&2; exit 1; fi
    sed -n 's#^// RUST: ##p' "$f" 2>/dev/null
    code=$(sed -n 's#^// EXIT: ##p' "$f" 2>/dev/null)
    exit "${code:-0}" ;;
esac
"#;

/// The fake `weftir`. Each file argument is the fake IR (the source).
///
/// - `read`: `F: ok` for each file, fails if a file has `UNREAD`.
/// - `typed`: a summary line; `F: body b1: bad` on stderr for `TYPEDBAD`.
/// - `init`: `F: body b0: no value` on stderr for `NOVALUE`; fails then.
/// - `run F ...`: the lines `// LEAN: X` of `F`, and `status: S` on stderr
///   from `// STATUS: S` (default `ok`).
/// - other commands: one line with the command and the number of files.
const WEFTIR: &str = r#"cmd=$1; shift
case "$cmd" in
  read) bad=0; for f; do if grep -q UNREAD "$f"; then echo "$f: lost"; bad=1; else echo "$f: ok"; fi; done; exit $bad ;;
  typed) echo "typed: $# files"; for f; do grep -q TYPEDBAD "$f" && echo "$f: body b1: bad" >&2; done; exit 0 ;;
  init) bad=0; for f; do if grep -q NOVALUE "$f"; then echo "$f: body b0: no value" >&2; bad=1; fi; done; exit $bad ;;
  run)
    f=$1
    sed -n 's#^// LEAN: ##p' "$f"
    st=$(sed -n 's#^// STATUS: ##p' "$f")
    echo "status: ${st:-ok}" >&2 ;;
  *) echo "$cmd $#" ;;
esac
"#;

/// The fake `lake`.
///
/// - `build --wfail`: fails with `error: build failed` if the directory has a
///   file `BROKEN`.
/// - `env lean F`: for each `#print axioms N` of `F`, a report; `N` that ends
///   with `Bad` uses `sorryAx`. Fails if the directory has `NOENV`.
/// - `build -q weftir`: nothing.
const LAKE: &str = r#"case "$1 $2" in
  "build --wfail") if [ -e BROKEN ]; then echo "error: build failed"; exit 1; fi ;;
  "env lean")
    if [ -e NOENV ]; then echo "no env"; exit 1; fi
    sed -n 's/^#print axioms //p' "$3" | while read -r n; do
      case "$n" in
        *Bad) echo "'$n' depends on axioms: [propext, sorryAx]" ;;
        *) echo "'$n' does not depend on any axioms" ;;
      esac
    done ;;
esac
"#;

/// The fake `verus`: verifies `LIB` (its first argument) and the files of its
/// directory. It fails with one error in the first file with `MUTANT`, and
/// with no result line if a file has `NORESULT`.
const VERUS: &str = r#"dir=$(dirname "$1")
if grep -rq NORESULT "$dir" 2>/dev/null; then echo "error: the build broke"; exit 1; fi
hit=$(grep -rl MUTANT "$dir" 2>/dev/null | head -1)
if [ -n "$hit" ]; then
  echo "error: assertion failed"
  echo "  --> ${hit#./}:2:5"
  echo "verification results:: 9 verified, 1 errors"
  exit 1
fi
echo "verification results:: 10 verified, 0 errors"
"#;

/// The fake tools in one directory.
pub struct Fakes {
    /// The directory of the fakes (removed on drop).
    pub _dir: fs::TempDir,
    /// `weft` and `weftir`.
    pub tools: Tools,
    /// `lake`.
    pub lake: PathBuf,
    /// `verus`.
    pub verus: PathBuf,
}

/// Writes all fakes.
pub fn fakes() -> Result<Fakes> {
    let dir = fs::temp_dir()?;
    let weft = script(dir.path(), "weft", WEFT)?;
    let weftir = script(dir.path(), "weftir", WEFTIR)?;
    let lake = script(dir.path(), "lake", LAKE)?;
    let verus = script(dir.path(), "verus", VERUS)?;
    Ok(Fakes {
        _dir: dir,
        tools: Tools { weft, weftir },
        lake,
        verus,
    })
}

/// Writes the files `files` (path, text) below a new directory.
pub fn tree(files: &[(&str, &str)]) -> Result<fs::TempDir> {
    let dir = fs::temp_dir()?;
    for (name, body) in files {
        fs::write_with_parents(dir.path().join(name), body)?;
    }
    Ok(dir)
}

/// Writes a link crate that passes `check-copies` below `root`: `proofs/link`
/// includes `crates/weft-verified/src/places.rs`. Also writes the other proof
/// crates.
pub fn link_tree(root: &Path) -> Result<()> {
    let files = [
        ("crates/weft-verified/src/lib.rs", "pub mod places;\n"),
        ("crates/weft-verified/src/places.rs", "pub fn place() {}\n"),
        (
            "proofs/link/src/lib.rs",
            "#[path = \"../../../crates/weft-verified/src/places.rs\"]\npub mod places;\nfn link() {}\n",
        ),
        ("proofs/link/src/effects/mod.rs", ""),
        ("proofs/link/INCLUDES", "../../../crates/weft-verified/src/places.rs\n"),
        ("proofs/borrowing/src/lib.rs", "fn b() {}\n"),
        ("proofs/effects/src/lib.rs", "fn e() {}\n"),
    ];
    for (name, body) in files {
        fs::write_with_parents(root.join(name), body)?;
    }
    Ok(())
}

mod tests {
    use super::*;

    /// Threads write scripts and run them at the same time. A script must
    /// always start.
    #[test]
    fn a_new_script_starts_while_other_threads_start_programs() -> Result<()> {
        let dir = fs::temp_dir()?;
        std::thread::scope(|s| {
            let mut threads = Vec::new();
            for t in 0..8 {
                let dir = dir.path();
                threads.push(s.spawn(move || -> Result<()> {
                    for i in 0..100 {
                        let p = script(dir, &format!("s{t}-{i}"), "echo \"a'b\" \\\\ %s\n")?;
                        let out = std::process::Command::new(&p).output()?;
                        assert_eq!(out.stdout, b"a'b \\ %s\n");
                    }
                    Ok(())
                }));
            }
            threads
                .into_iter()
                .try_for_each(|t| t.join().expect("a thread panicked"))
        })
    }
}
