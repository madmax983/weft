//! Small text and path helpers that the tasks share.

use std::collections::BTreeSet;
use std::path::{Component, Path, PathBuf};

use smop::prelude::*;

/// Makes `path` lexically normal: no `.`, and each `..` removes the part
/// before it if there is one. Leading `..` parts stay. Symbolic links are not
/// followed (as `realpath -m` when no part is a link).
pub fn normalize(path: &Path) -> PathBuf {
    let mut parts: Vec<Component<'_>> = Vec::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => match parts.last() {
                Some(Component::Normal(_)) => {
                    parts.pop();
                }
                Some(Component::RootDir | Component::Prefix(_)) => {}
                _ => parts.push(part),
            },
            other => parts.push(other),
        }
    }
    if parts.is_empty() {
        return PathBuf::from(".");
    }
    parts.iter().collect()
}

/// The path with `/` between its parts, on each platform.
pub fn slash(path: &Path) -> String {
    path.to_string_lossy().replace('\\', "/")
}

/// The files below `dirs` (relative to `root`) whose name ends with `suffix`,
/// as `/`-separated paths relative to `root`, sorted. A missing directory
/// has no files.
pub fn files_below(root: &Path, dirs: &[&str], suffix: &str) -> Result<Vec<String>> {
    let mut out = BTreeSet::new();
    for dir in dirs {
        let abs = root.join(dir);
        if !abs.is_dir() {
            continue;
        }
        for file in fs::walk(&abs)? {
            let rel = file.strip_prefix(root).unwrap_or(&file);
            let rel = slash(rel);
            if rel.ends_with(suffix) {
                out.insert(rel);
            }
        }
    }
    Ok(out.into_iter().collect())
}

/// The name of a work file for corpus file `rel`: each `/` becomes `_`.
pub fn flat_name(rel: &str) -> String {
    rel.replace('/', "_")
}

/// Whether some line of `text` starts with `prefix`.
pub fn has_line_starting(text: &str, prefix: &str) -> bool {
    text.lines().any(|l| l.starts_with(prefix))
}

/// The lines of a list file: no line that starts with `#`, no empty line.
pub fn list_lines(text: &str) -> Vec<String> {
    text.lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_owned)
        .collect()
}

/// The last `n` lines of `text`.
pub fn tail(text: &str, n: usize) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(n)..].join("\n")
}

/// A short line diff of `old` and `new`: the lines only in `old` with `-`,
/// then the lines only in `new` with `+`. Both lists must be sorted.
pub fn sorted_diff(old: &[String], new: &[String]) -> Vec<String> {
    let new_set: BTreeSet<&String> = new.iter().collect();
    let old_set: BTreeSet<&String> = old.iter().collect();
    let mut out: Vec<String> = old
        .iter()
        .filter(|l| !new_set.contains(l))
        .map(|l| format!("-{l}"))
        .collect();
    out.extend(
        new.iter()
            .filter(|l| !old_set.contains(l))
            .map(|l| format!("+{l}")),
    );
    out
}

/// The first lines where `a` and `b` differ, at most `max`, as
/// `< line of a` and `> line of b`.
pub fn line_diff(a: &str, b: &str, max: usize) -> Vec<String> {
    let a: Vec<&str> = a.lines().collect();
    let b: Vec<&str> = b.lines().collect();
    let mut out = Vec::new();
    for i in 0..a.len().max(b.len()) {
        let (x, y) = (a.get(i), b.get(i));
        if x == y {
            continue;
        }
        if let Some(x) = x {
            out.push(format!("{}c< {x}", i + 1));
        }
        if let Some(y) = y {
            out.push(format!("{}c> {y}", i + 1));
        }
        if out.len() >= max {
            break;
        }
    }
    out.truncate(max);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalize_keeps_leading_parent_parts() {
        let p = normalize(Path::new("./effects/../../../crates/x.rs"));
        assert_eq!(slash(&p), "../../crates/x.rs");
        let p = normalize(Path::new("effects/../../../../crates/x.rs"));
        assert_eq!(slash(&p), "../../../crates/x.rs");
        assert_eq!(slash(&normalize(Path::new("./a/./b"))), "a/b");
        assert_eq!(normalize(Path::new("a/..")), PathBuf::from("."));
    }

    #[test]
    fn normalize_stops_at_the_root() {
        assert_eq!(slash(&normalize(Path::new("/a/../../b"))), "/b");
    }

    #[test]
    fn list_lines_skip_comments_and_empty_lines() {
        let got = list_lines("# head\n\na\n #not\nb\n");
        assert_eq!(got, vec!["a", " #not", "b"]);
    }

    #[test]
    fn flat_names_and_line_prefixes() {
        assert_eq!(flat_name("tests/programs/a.wf"), "tests_programs_a.wf");
        assert!(has_line_starting("x\n// facts of f\n", "// facts of"));
        assert!(!has_line_starting("x // facts of f\n", "// facts of"));
    }

    #[test]
    fn tail_gives_the_last_lines() {
        assert_eq!(tail("a\nb\nc\n", 2), "b\nc");
        assert_eq!(tail("a", 5), "a");
        assert_eq!(tail("", 3), "");
    }

    #[test]
    fn sorted_diff_marks_both_sides() {
        let old = vec!["a".to_owned(), "b".to_owned()];
        let new = vec!["b".to_owned(), "c".to_owned()];
        assert_eq!(sorted_diff(&old, &new), vec!["-a", "+c"]);
        assert!(sorted_diff(&old, &old).is_empty());
    }

    #[test]
    fn line_diff_shows_the_first_differences() {
        let d = line_diff("a\nb\nc\n", "a\nx\n", 5);
        assert_eq!(d, vec!["2c< b", "2c> x", "3c< c"]);
        assert_eq!(line_diff("a\nb\nc", "x\ny\nz", 2).len(), 2);
        assert!(line_diff("a", "a", 5).is_empty());
    }

    #[test]
    fn files_below_finds_sorted_suffix_matches() -> Result<()> {
        let dir = fs::temp_dir()?;
        let root = dir.path();
        fs::write_with_parents(root.join("t/b.wf"), "")?;
        fs::write_with_parents(root.join("t/sub/a.wf"), "")?;
        fs::write_with_parents(root.join("t/c.rs"), "")?;
        fs::write_with_parents(root.join("u/d.wf"), "")?;
        let got = files_below(root, &["u", "t", "missing"], ".wf")?;
        assert_eq!(got, vec!["t/b.wf", "t/sub/a.wf", "u/d.wf"]);
        Ok(())
    }
}
