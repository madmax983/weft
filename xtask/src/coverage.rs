//! The tests in parts: `test-part`, and the line coverage in parts
//! (`coverage-part` and `coverage-merge`).
//!
//! All tests need hours, and GitHub gives a job six hours. So the workflow runs
//! the tests in [`PARTS`] jobs, without and with coverage. Each coverage job
//! writes the lines that its tests ran, in the lcov format. The last job joins
//! the files and checks the bound. Each test program is in exactly one part.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use smop::prelude::*;

use crate::text;

/// The number of parts (the matrices of the jobs `test-part` and
/// `coverage-part` in `.github/workflows/ci.yml` have the same number).
pub const PARTS: usize = 4;

/// The smallest line coverage, in percent.
pub const BOUND: usize = 85;

/// The slow test programs, with their minutes under coverage in CI on
/// 2026-12-31. Each other test program counts as one minute. A wrong number
/// makes a part slow, but no test gets lost.
const SLOW: &[(&str, u32)] = &[
    ("clause_values", 27),
    ("kept_closures", 18),
    ("frame_refs", 18),
    ("ref_values", 15),
    ("stated_results", 11),
    ("handler_values", 11),
    ("carrier_values", 11),
    ("parts_across_resumes", 11),
    ("enum_values", 9),
    ("task_fn_values", 9),
    ("runs_and_handlers", 8),
    ("kept_rc_refs", 7),
    ("enum_payload_refs", 7),
    ("later_runs", 6),
    ("self_references", 5),
    ("stopped_code", 5),
    ("shared_places", 5),
    ("failure_paths", 5),
    ("param_closure_values", 5),
    ("tier1", 5),
    ("rc_task_values", 5),
    ("factgen_units", 5),
    ("two_handlers", 5),
    ("copied_refs", 4),
    ("embed", 4),
    ("nested_fn_values", 4),
    ("self_refs", 4),
    ("moved_bodies", 3),
    ("ir_preview", 3),
    ("callee_tasks", 3),
    ("stored_values", 3),
    ("repeated_operations", 3),
    ("two_callback_results", 3),
    ("held_closures", 3),
    ("referenced_holders", 3),
    ("callback_args", 3),
    ("callee_values", 2),
    ("thir", 2),
    ("rc_references", 2),
    ("returned_closures", 2),
    ("clause_leftovers", 2),
    ("shared_ref_state", 2),
    ("shared_objects", 2),
    ("linear_callbacks", 2),
    ("result_values", 2),
    ("moved_calls", 2),
    ("closure_values", 2),
    ("callback_stores", 2),
];

/// The names of the integration tests of the workspace: the files
/// `<crate>/tests/<name>.rs`, and the directories `<crate>/tests/<name>` with
/// a `main.rs`. Two crates can have a test with the same name: cargo runs
/// both for one `--test <name>`.
pub fn test_names(root: &Path) -> Result<BTreeSet<String>> {
    let files = text::files_below(root, &["crates", "xtask"], ".rs")?;
    Ok(files.iter().filter_map(|f| test_name(f)).collect())
}

/// The name of the integration test that file `rel` makes.
fn test_name(rel: &str) -> Option<String> {
    let parts: Vec<&str> = rel.split('/').collect();
    let (["crates", _, "tests", below @ ..] | ["xtask", "tests", below @ ..]) = parts.as_slice()
    else {
        return None;
    };
    match below {
        [file] => file.strip_suffix(".rs").map(str::to_owned),
        [dir, "main.rs"] => Some((*dir).to_owned()),
        _ => None,
    }
}

/// The tests of each of `n` parts: the slowest test first, each test to the
/// part that has the least minutes at that time.
fn split(names: &BTreeSet<String>, n: usize) -> Vec<Vec<String>> {
    let minutes = |name: &str| SLOW.iter().find(|s| s.0 == name).map_or(1, |s| s.1);
    let mut order: Vec<(u32, &String)> = names.iter().map(|s| (minutes(s), s)).collect();
    order.sort_by_key(|&(m, s)| (std::cmp::Reverse(m), s));
    let mut parts: Vec<(u32, Vec<String>)> = vec![(0, Vec::new()); n];
    for (m, name) in order {
        if let Some(p) = parts.iter_mut().min_by_key(|p| p.0) {
            p.0 += m;
            p.1.push(name.clone());
        }
    }
    parts.into_iter().map(|p| p.1).collect()
}

/// The arguments of cargo for part `part` (from 1) after the arguments `first`:
/// its integration tests, and in part 1 also the unit tests and the examples.
fn part_args(names: &BTreeSet<String>, part: usize, first: &[&str]) -> Result<Vec<String>> {
    let parts = split(names, PARTS);
    let Some(mine) = part.checked_sub(1).and_then(|i| parts.get(i)) else {
        bail!("no part {part}: the parts are 1 to {PARTS}");
    };
    let mut args: Vec<String> = first.iter().map(|s| (*s).to_owned()).collect();
    if part == 1 {
        args.extend(["--lib", "--bins", "--examples"].map(str::to_owned));
    }
    for t in mine {
        args.extend(["--test".to_owned(), t.clone()]);
    }
    Ok(args)
}

/// Runs the tests of part `part` and writes their lines to `out` (needs
/// `cargo-llvm-cov`).
pub fn part(root: &Path, part: usize, out: &Path) -> Result<()> {
    let out = text::slash(out);
    let first = ["llvm-cov", "--workspace", "--lcov", "--output-path", &out];
    let args = part_args(&test_names(root)?, part, &first)?;
    sh::cargo().args(args).dir(root).echo().run()
}

/// Runs the tests of part `part` without coverage. Part 1 also runs the tests
/// in the documentation. All parts together run what `cargo test --workspace`
/// runs.
pub fn test_part(root: &Path, part: usize) -> Result<()> {
    let args = part_args(&test_names(root)?, part, &["test", "--workspace"])?;
    sh::cargo().args(args).dir(root).echo().run()?;
    if part == 1 {
        let doc = ["test", "--workspace", "--doc"];
        sh::cargo().args(doc).dir(root).echo().run()?;
    }
    Ok(())
}

/// The lines of each file: true if a test ran the line.
type Lines = BTreeMap<String, BTreeMap<u32, bool>>;

/// Joins the lines of the lcov text `lcov` into `lines`.
fn join(lines: &mut Lines, lcov: &str) -> Result<()> {
    let mut file: Option<&mut BTreeMap<u32, bool>> = None;
    for row in lcov.lines() {
        if let Some(name) = row.strip_prefix("SF:") {
            file = Some(lines.entry(name.to_owned()).or_default());
        } else if row == "end_of_record" {
            file = None;
        } else if let Some(data) = row.strip_prefix("DA:") {
            let mut cells = data.split(',');
            let line = cells.next().and_then(|x| x.parse::<u32>().ok());
            let count = cells.next().and_then(|x| x.parse::<u64>().ok());
            let (Some(line), Some(count), Some(at)) = (line, count, file.as_mut()) else {
                bail!("bad lcov row `{row}`");
            };
            *at.entry(line).or_default() |= count > 0;
        }
    }
    Ok(())
}

/// Joins the files `part-<n>.lcov` below `dir` and checks the bound. Each
/// part must have a file: a lost part is an error.
pub fn merge(dir: &Path) -> Result<()> {
    let mut lines = Lines::new();
    for n in 1..=PARTS {
        let file = dir.join(format!("part-{n}.lcov"));
        let text = fs::read_string(&file)?;
        if !text.contains("DA:") {
            bail!("{} has no lines", file.display());
        }
        join(&mut lines, &text)?;
    }
    let all: usize = lines.values().map(BTreeMap::len).sum();
    let hit = lines.values().flat_map(BTreeMap::values);
    let hit = hit.filter(|x| **x).count();
    for (file, rows) in &lines {
        let ran = rows.values().filter(|x| **x).count();
        println!("{:>6} of {:>6} lines  {file}", ran, rows.len());
    }
    println!("{hit} of {all} lines ({} %)", hit * 100 / all.max(1));
    if hit * 100 < all * BOUND {
        bail!("the line coverage is below {BOUND} %");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(all: &[&str]) -> BTreeSet<String> {
        all.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn each_test_of_the_workspace_is_in_one_part() -> Result<()> {
        let root = path::workspace_root()?;
        let all = test_names(&root)?;
        assert!(all.len() > 100, "{}", all.len());
        let parts = split(&all, PARTS);
        assert_eq!(parts.iter().map(Vec::len).sum::<usize>(), all.len());
        let joined: BTreeSet<String> = parts.into_iter().flatten().collect();
        assert_eq!(joined, all);
        for (name, _) in SLOW {
            assert!(all.contains(*name), "no test {name}: remove it from SLOW");
        }
        Ok(())
    }

    #[test]
    fn the_workflow_has_a_job_for_each_part() -> Result<()> {
        let root = path::workspace_root()?;
        let yml = fs::read_string(root.join(".github/workflows/ci.yml"))?;
        let parts: Vec<String> = (1..=PARTS).map(|n| n.to_string()).collect();
        let row = format!("part: [{}]", parts.join(", "));
        // The jobs `test-part` and `coverage-part`.
        assert_eq!(yml.matches(&row).count(), 2, "`{row}` in ci.yml");
        Ok(())
    }

    #[test]
    fn a_test_name_is_a_file_or_a_directory_with_main() {
        let name = |s: &str| test_name(s);
        assert_eq!(name("crates/a/tests/x.rs"), Some("x".to_owned()));
        assert_eq!(name("xtask/tests/z.rs"), Some("z".to_owned()));
        assert_eq!(name("crates/a/tests/y/main.rs"), Some("y".to_owned()));
        assert_eq!(name("crates/a/tests/y/mod.rs"), None);
        assert_eq!(name("crates/a/src/tests/x.rs"), None);
    }

    #[test]
    fn slow_tests_go_to_different_parts() {
        let all = names(&["clause_values", "ref_values", "kept_closures", "a", "b"]);
        let parts = split(&all, 3);
        assert_eq!(parts[0], ["clause_values"]);
        assert_eq!(parts[1], ["kept_closures"]);
        assert_eq!(parts[2], ["ref_values", "a", "b"]);
    }

    #[test]
    fn part_one_has_the_unit_tests() -> Result<()> {
        let all = names(&["a", "b", "c", "d"]);
        let first = ["test", "--workspace"];
        let one = part_args(&all, 1, &first)?.join(" ");
        assert_eq!(one, "test --workspace --lib --bins --examples --test a");
        let two = part_args(&all, 2, &first)?.join(" ");
        assert_eq!(two, "test --workspace --test b");
        assert!(part_args(&all, 0, &first).is_err());
        assert!(part_args(&all, PARTS + 1, &first).is_err());
        Ok(())
    }

    fn dir_with(texts: &[&str]) -> Result<fs::TempDir> {
        let dir = fs::temp_dir()?;
        for (i, t) in texts.iter().enumerate() {
            fs::write_with_parents(dir.path().join(format!("part-{}.lcov", i + 1)), t)?;
        }
        Ok(dir)
    }

    #[test]
    fn a_line_that_one_part_ran_is_covered() -> Result<()> {
        let mut lines = Lines::new();
        join(&mut lines, "SF:f\nDA:1,0\nDA:2,4\nend_of_record\n")?;
        join(&mut lines, "SF:f\nDA:1,3\nDA:3,0\nend_of_record\n")?;
        let f = BTreeMap::from([(1, true), (2, true), (3, false)]);
        assert_eq!(lines, Lines::from([("f".to_owned(), f)]));
        assert!(join(&mut lines, "DA:1,1\n").is_err());
        assert!(join(&mut lines, "SF:f\nDA:x,1\n").is_err());
        Ok(())
    }

    #[test]
    fn the_merge_checks_the_bound_and_the_parts() -> Result<()> {
        // 17 of 20 lines are 85 %.
        let rows = |ran: u32| {
            let da = |n| format!("DA:{n},{}\n", u32::from(n <= ran));
            let all: String = (1..=20).map(da).collect();
            format!("SF:f\n{all}end_of_record\n")
        };
        let (good, bad) = (rows(17), rows(16));
        merge(dir_with(&[&bad, &bad, &good, &bad])?.path())?;
        assert!(merge(dir_with(&[&bad, &bad, &bad, &bad])?.path()).is_err());
        assert!(merge(dir_with(&[&good, &good, &good])?.path()).is_err());
        assert!(merge(dir_with(&[&good, &good, &good, ""])?.path()).is_err());
        Ok(())
    }
}
