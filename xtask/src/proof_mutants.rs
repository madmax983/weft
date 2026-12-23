//! Generated mutants of the proofs (ADR 0020).
//!
//! The hand-written mutation tables (`proofs/*/mutations`, ADR 0008) show
//! that each theorem fails for the mistakes that its author thought of. The
//! generated mutants ask a wider question: which changes to the verified code
//! and to the models do the proofs NOT see?
//!
//! - A mutant of exec code (`crates/weft-verified`, the exec functions of the
//!   proof crates) that still verifies is a behavior that no `ensures` pins:
//!   the spec of that function is too weak for that line.
//! - A mutant of a spec function (a model, a property) that still verifies is
//!   a part of the model that no proof reads: a vacuous or dead part.
//! - For Lean, a mutant of a `def` that still builds is a part of the
//!   semantics or of the rules that no theorem reads.
//!
//! The generator reads the sources line by line. It changes only lines of the
//! bodies of exec and spec functions (Verus) or of `def`s (Lean). It never
//! changes a `proof fn`, a `theorem`, a `requires`, `ensures`, `invariant` or
//! `decreases` clause, a `proof { }` block or an `assert`. The operators:
//!
//! | name   | change                                                   |
//! |--------|----------------------------------------------------------|
//! | `rel`  | ` < ` and ` <= `, ` > ` and ` >= ` (both ways)          |
//! | `eq`   | ` == ` and ` != ` (both ways)                            |
//! | `and`  | ` && ` and ` \|\| ` (both ways)                          |
//! | `bool` | `true` and `false` (both ways)                           |
//! | `not`  | `if !` and `while !` lose the `!`                        |
//! | `inc`  | ` + 1` to ` + 0`, ` - 1` to ` - 0`                       |
//! | `stmt` | remove a statement (exec code; not `let`, not `return`)  |
//! | `conj` | remove a conjunct line `&&& ...` or `\|\|\| ...` (spec)  |
//!
//! Each mutant has a name `FILE:FN:OP@HASH`: `HASH` is a hash of the line
//! and of its place among equal mutants of the function. So the name stays
//! the same when other lines change. A mutant is *killed* if the proofs
//! fail with an error count; *invalid* if they fail with no error count (the
//! change does not compile: it does not count); it *survives* if they pass.
//! A surviving mutant needs a stronger spec, a new proof, or an entry in the
//! ledger `proofs/mutants/survivors.txt` with the reason (an equivalent
//! change, for example).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use smop::prelude::*;

use crate::mutations::{copy_tree, verus_result};
use crate::verus::Verus;

/// The language of a source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang {
    /// Verus (Rust in `verus! { }`).
    Verus,
    /// Lean 4.
    Lean,
}

/// The kind of function that holds a line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    /// Exec code (Verus).
    Exec,
    /// A spec function (Verus) or a `def` (Lean).
    Spec,
}

/// One mutant: one line of one file, changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Site {
    /// The name of the mutant.
    pub id: String,
    /// The line number (from 1).
    pub line: usize,
    /// The function that holds the line.
    pub func: String,
    /// The kind of the function.
    pub kind: FnKind,
    /// The operator.
    pub op: &'static str,
    /// The line after the change (empty: the line is removed).
    pub new: String,
}

/// The FNV-1a hash (32 bits) of `text`, as 8 hex digits.
pub fn hash(text: &str) -> String {
    let mut h: u32 = 0x811c_9dc5;
    for b in text.bytes() {
        h ^= u32::from(b);
        h = h.wrapping_mul(0x0100_0193);
    }
    format!("{h:08x}")
}

/// The change of each operator of a binary token: `(op, from, to)`.
const SWAPS: [(&str, &str, &str); 12] = [
    ("rel", " < ", " <= "),
    ("rel", " <= ", " < "),
    ("rel", " > ", " >= "),
    ("rel", " >= ", " > "),
    ("eq", " == ", " != "),
    ("eq", " != ", " == "),
    ("and", " && ", " || "),
    ("and", " || ", " && "),
    ("inc", " + 1", " + 0"),
    ("inc", " - 1", " - 0"),
    ("not", "if !", "if "),
    ("not", "while !", "while "),
];

/// The changes of the Lean operators (in place of the Rust ones).
const LEAN_SWAPS: [(&str, &str, &str); 10] = [
    ("rel", " < ", " ≤ "),
    ("rel", " ≤ ", " < "),
    ("eq", " == ", " != "),
    ("eq", " != ", " == "),
    ("and", " && ", " || "),
    ("and", " || ", " && "),
    ("inc", " + 1", " + 0"),
    ("inc", " - 1", " - 0"),
    ("not", "if !", "if "),
    ("not", "!(", "("),
];

/// The code of a line: the text before a `//` (Verus) or `--` (Lean)
/// comment.
fn code(line: &str, lang: Lang) -> &str {
    let mark = match lang {
        Lang::Verus => "//",
        Lang::Lean => "--",
    };
    line.find(mark).map_or(line, |i| &line[..i])
}

/// The ends of each match of `pat` in `s`, at a word boundary for words.
fn find_all(s: &str, pat: &str) -> Vec<usize> {
    let word = pat.chars().all(char::is_alphanumeric);
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(i) = s.get(from..).and_then(|t| t.find(pat)) {
        let at = from + i;
        let end = at + pat.len();
        let ok = !word
            || (!s[..at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
                && !s[end..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_'));
        if ok {
            out.push(at);
        }
        from = end;
    }
    out
}

/// The changes of one line of code: `(op, new line)`.
fn line_changes(line: &str, kind: FnKind, lang: Lang) -> Vec<(&'static str, String)> {
    let c = code(line, lang);
    let mut out = Vec::new();
    // A string can hold any text: leave such lines alone.
    if c.contains('"') {
        return out;
    }
    let swaps: &[(&str, &str, &str)] = match lang {
        Lang::Verus => &SWAPS,
        Lang::Lean => &LEAN_SWAPS,
    };
    for &(op, from, to) in swaps {
        for at in find_all(c, from) {
            // `<` of a generic type (`Vec<u8>`) has no spaces, so it does
            // not match. `if !` must start the expression of the line.
            let new = format!("{}{to}{}", &line[..at], &line[at + from.len()..]);
            out.push((op, new));
        }
    }
    for (from, to) in [("true", "false"), ("false", "true")] {
        for at in find_all(c, from) {
            out.push((
                "bool",
                format!("{}{to}{}", &line[..at], &line[at + from.len()..]),
            ));
        }
    }
    let t = c.trim();
    match (lang, kind) {
        (Lang::Verus, FnKind::Spec) | (Lang::Lean, _) => {
            if t.starts_with("&&& ") || t.starts_with("||| ") {
                out.push(("conj", String::new()));
            }
        }
        (Lang::Verus, FnKind::Exec) => {
            let balanced = t.matches('(').count() == t.matches(')').count()
                && !t.contains('{')
                && !t.contains('}');
            if t.ends_with(';')
                && balanced
                && !t.starts_with("let ")
                && !t.starts_with("return")
                && !t.starts_with("break")
                && !t.starts_with("continue")
            {
                out.push(("stmt", String::new()));
            }
        }
    }
    out
}

/// The brace depth change of a line of code.
fn depth_delta(c: &str) -> i64 {
    let open = i64::try_from(c.matches('{').count()).unwrap_or(0);
    let close = i64::try_from(c.matches('}').count()).unwrap_or(0);
    open - close
}

/// True if a line starts a clause of a function or of a loop.
fn is_clause(t: &str) -> bool {
    [
        "requires",
        "ensures",
        "invariant",
        "decreases",
        "recommends",
    ]
    .iter()
    .any(|k| t == *k || t.starts_with(&format!("{k} ")))
}

/// The name and kind of a Verus function that a line declares, or `None`.
fn verus_fn(t: &str) -> Option<(String, Option<FnKind>)> {
    let words: Vec<&str> = t.split_whitespace().collect();
    let i = words.iter().position(|w| *w == "fn")?;
    let before = &words[..i];
    let ok = before.iter().all(|w| {
        matches!(
            *w,
            "pub" | "pub(crate)" | "open" | "closed" | "spec" | "proof" | "exec" | "const"
        )
    });
    if !ok {
        return None;
    }
    let name: String = words
        .get(i + 1)?
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    let kind = if before.contains(&"proof") {
        None
    } else if before.contains(&"spec") {
        Some(FnKind::Spec)
    } else {
        Some(FnKind::Exec)
    };
    Some((name, kind))
}

/// A ghost region of exec code: lines that are not code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ghost {
    /// The clauses of a loop, until the `{` of its body. The depth is the
    /// depth before the clauses.
    Clauses(i64),
    /// A ghost statement (`proof { }`, `assert(...)`, `assert ... by { }`),
    /// also on more than one line. It ends at a line that ends with `;` or
    /// `}` when the depth is back at this depth.
    Block(i64),
}

/// The line ends a statement (`;`) or a block (`}`, `};`, `},`).
fn ends_stmt(t: &str) -> bool {
    t.ends_with(';') || t.ends_with('}') || t.ends_with("},")
}

/// The state of the Verus scanner inside a function.
struct InFn {
    name: String,
    kind: Option<FnKind>,
    /// The body has started.
    body: bool,
    /// A clause (`requires`, `ensures`, ...) of the signature has started.
    clauses: bool,
    /// The brace depth inside the function.
    depth: i64,
    /// The ghost region of the line, if any.
    ghost: Option<Ghost>,
}

/// The mutants of one Verus source file. `file` is its path for the names.
///
/// The scanner follows the layout of `verusfmt`: the clauses of a function
/// or of a loop come on their own lines, and the `{` of the body is alone on
/// its line after them.
pub fn verus_sites(file: &str, src: &str) -> Vec<Site> {
    let mut raw: Vec<(usize, String, FnKind, &'static str, String, String)> = Vec::new();
    let mut cur: Option<InFn> = None;
    for (i, line) in src.lines().enumerate() {
        let c = code(line, Lang::Verus);
        let t = c.trim();
        if t.starts_with("#[cfg(test)]") || t.starts_with("} // verus!") {
            break;
        }
        let Some(f) = cur.as_mut() else {
            if let Some((name, kind)) = verus_fn(t) {
                let depth = depth_delta(c);
                // A one-line function (`fn f() { x }`) has no line to change.
                if depth <= 0 && t.ends_with('}') {
                    continue;
                }
                cur = Some(InFn {
                    name,
                    kind,
                    // With no clauses the line ends with the `{` of the body.
                    body: depth > 0 && t.ends_with('{'),
                    clauses: false,
                    depth,
                    ghost: None,
                });
            }
            continue;
        };
        if !f.body {
            // A new declaration before the body: the earlier one had no body
            // that the scanner found. Start again at the new declaration, so
            // that the earlier one cannot take its body.
            if let Some((name, kind)) = verus_fn(t) {
                let depth = depth_delta(c);
                cur = (depth > 0 || !t.ends_with('}')).then(|| InFn {
                    name,
                    kind,
                    body: depth > 0 && t.ends_with('{'),
                    clauses: false,
                    depth,
                    ghost: None,
                });
                continue;
            }
        }
        let before = f.depth;
        f.depth += depth_delta(c);
        if !f.body {
            // The signature and the clauses. In the clauses the body starts
            // at a `{` alone. Before the clauses, the last line of a
            // signature on more than one line (`) -> bool {`) can open it.
            if is_clause(t) {
                f.clauses = true;
            }
            if f.depth == 1 && (t == "{" || (!f.clauses && t.ends_with('{'))) {
                f.body = true;
            } else if f.depth < 0 {
                cur = None;
            }
            continue;
        }
        if f.depth <= 0 {
            cur = None;
            continue;
        }
        let Some(kind) = f.kind else {
            continue;
        };
        match f.ghost {
            Some(Ghost::Clauses(d)) => {
                if (t == "{" && f.depth == d + 1) || f.depth < d {
                    f.ghost = None;
                }
                continue;
            }
            Some(Ghost::Block(d)) => {
                if f.depth <= d && ends_stmt(t) {
                    f.ghost = None;
                }
                continue;
            }
            None => {}
        }
        if is_clause(t) {
            f.ghost = Some(Ghost::Clauses(before));
            continue;
        }
        let ghost = t.starts_with("proof {")
            || t.starts_with("assert")
            || t.starts_with("let ghost")
            || t.starts_with("let tracked")
            || t.starts_with("reveal")
            || t.contains("lemma_")
            || t.contains("Ghost(")
            || t.contains("Tracked(");
        if ghost {
            if f.depth > before || !ends_stmt(t) {
                f.ghost = Some(Ghost::Block(before));
            }
            continue;
        }
        if t.starts_with("#[") {
            continue;
        }
        for (op, new) in line_changes(line, kind, Lang::Verus) {
            raw.push((i + 1, f.name.clone(), kind, op, new, line.trim().to_owned()));
        }
    }
    name_sites(file, raw)
}

/// The name of a Lean declaration that a line starts, and whether its body
/// can change (`def`, `abbrev`, `instance`), or `None` for a line that
/// starts no declaration.
fn lean_decl(t: &str) -> Option<(String, bool)> {
    let words: Vec<&str> = t.split_whitespace().collect();
    let mut i = 0;
    while words.get(i).is_some_and(|w| {
        matches!(
            *w,
            "private" | "protected" | "noncomputable" | "partial" | "@[simp]" | "@[reducible]"
        ) || w.starts_with("@[")
    }) {
        i += 1;
    }
    let kw = *words.get(i)?;
    let body = matches!(kw, "def" | "abbrev");
    let decl = body
        || matches!(
            kw,
            "theorem"
                | "lemma"
                | "instance"
                | "structure"
                | "inductive"
                | "class"
                | "example"
                | "axiom"
                | "opaque"
                | "namespace"
                | "section"
                | "end"
                | "open"
                | "mutual"
                | "variable"
                | "set_option"
                | "import"
                | "attribute"
                | "deriving"
        );
    if !decl {
        return None;
    }
    let name = words
        .get(i + 1)
        .map_or_else(String::new, |w| (*w).to_owned());
    Some((name, body))
}

/// The mutants of one Lean source file: lines of the bodies of `def`s and
/// `abbrev`s (after `:=` or in `|` match arms), not of theorems.
pub fn lean_sites(file: &str, src: &str) -> Vec<Site> {
    let mut raw = Vec::new();
    let mut cur: Option<String> = None;
    let mut in_body = false;
    let mut in_comment = false;
    for (i, line) in src.lines().enumerate() {
        let t = line.trim();
        if in_comment {
            in_comment = !t.contains("-/");
            continue;
        }
        if t.starts_with("/-") {
            in_comment = !t.contains("-/");
            continue;
        }
        // A declaration starts at column 0.
        if !line.starts_with(' ') && !t.is_empty() {
            if let Some((name, body)) = lean_decl(t) {
                cur = body.then_some(name);
                in_body =
                    code(t, Lang::Lean).contains(":=") || code(t, Lang::Lean).ends_with("where");
                // A body on the line of the declaration: change only the
                // text after `:=`, never the signature.
                let c = code(line, Lang::Lean);
                if let (Some(name), Some(at)) = (cur.as_ref(), c.find(":=")) {
                    let (head, tail) = line.split_at(at + 2);
                    if !tail.contains(" by ") && !tail.trim_start().starts_with("by") {
                        for (op, new) in line_changes(tail, FnKind::Spec, Lang::Lean) {
                            if !new.is_empty() {
                                raw.push((
                                    i + 1,
                                    name.clone(),
                                    FnKind::Spec,
                                    op,
                                    format!("{head}{new}"),
                                    line.trim().to_owned(),
                                ));
                            }
                        }
                    }
                }
                continue;
            }
        }
        let Some(name) = cur.as_ref() else {
            continue;
        };
        let c = code(line, Lang::Lean);
        if !in_body {
            // The signature of the def: its body starts after `:=` or with
            // the first match arm.
            if c.contains(":=")
                || c.trim_start().starts_with('|')
                || c.trim_end().ends_with("where")
            {
                in_body = true;
            } else {
                continue;
            }
            if !c.trim_start().starts_with('|') {
                continue;
            }
        }
        // A proof inside a def (`by ...`, `decreasing_by`, `termination_by`)
        // is not code.
        if t.starts_with("termination_by") || t.starts_with("decreasing_by") || t.contains(" by ") {
            continue;
        }
        for (op, new) in line_changes(line, FnKind::Spec, Lang::Lean) {
            raw.push((
                i + 1,
                name.clone(),
                FnKind::Spec,
                op,
                new,
                line.trim().to_owned(),
            ));
        }
    }
    name_sites(file, raw)
}

/// Names the raw mutants of one file.
fn name_sites(
    file: &str,
    raw: Vec<(usize, String, FnKind, &'static str, String, String)>,
) -> Vec<Site> {
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    raw.into_iter()
        .map(|(line, func, kind, op, new, old)| {
            let key = format!("{func}\n{old}\n{new}");
            let n = seen.entry(key.clone()).or_insert(0);
            let id = format!("{file}:{func}:{op}@{}", hash(&format!("{key}\n{n}")));
            *n += 1;
            Site {
                id,
                line,
                func,
                kind,
                op,
                new,
            }
        })
        .collect()
}

/// A group of sources whose mutants run one way.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, clap::ValueEnum)]
pub enum Target {
    /// `crates/weft-verified/src` (Verus on the crate, then the link).
    Verified,
    /// `proofs/borrowing/src` (the crate, then the link).
    Borrowing,
    /// `proofs/effects/src` (the crate, then the link).
    Effects,
    /// The own files of `proofs/link/src` (the link).
    Link,
    /// `proofs/lean/Weft` (`cargo xtask lean-verify`).
    Lean,
}

impl Target {
    /// All targets.
    pub const ALL: [Self; 5] = [
        Self::Verified,
        Self::Borrowing,
        Self::Effects,
        Self::Link,
        Self::Lean,
    ];

    /// The directory of the sources, relative to the root.
    pub const fn dir(self) -> &'static str {
        match self {
            Self::Verified => "crates/weft-verified/src",
            Self::Borrowing => "proofs/borrowing/src",
            Self::Effects => "proofs/effects/src",
            Self::Link => "proofs/link/src",
            Self::Lean => "proofs/lean/Weft",
        }
    }

    const fn lang(self) -> Lang {
        match self {
            Self::Lean => Lang::Lean,
            _ => Lang::Verus,
        }
    }
}

/// The source files of a directory, recursively, sorted, relative to `root`.
fn files(root: &Path, dir: &str, ext: &str) -> Result<Vec<String>> {
    let mut out = Vec::new();
    let mut todo = vec![root.join(dir)];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).with_context(|| format!("read {}", d.display()))? {
            let p = e?.path();
            if p.is_dir() {
                todo.push(p);
            } else if p.extension().is_some_and(|x| x == ext) {
                if let Ok(rel) = p.strip_prefix(root) {
                    out.push(rel.to_string_lossy().into_owned());
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The mutants of a target: `(file, site)`, in the order of the files.
pub fn target_sites(root: &Path, t: Target) -> Result<Vec<(String, Site)>> {
    let ext = match t.lang() {
        Lang::Verus => "rs",
        Lang::Lean => "lean",
    };
    let mut out = Vec::new();
    for f in files(root, t.dir(), ext)? {
        let src = fs::read_string(root.join(&f))?;
        let sites = match t.lang() {
            Lang::Verus => verus_sites(&f, &src),
            Lang::Lean => lean_sites(&f, &src),
        };
        out.extend(sites.into_iter().map(|s| (f.clone(), s)));
    }
    Ok(out)
}

/// A small deterministic random generator (`SplitMix64`), so that a seed
/// gives the same sample on each machine.
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// `n` items of `items` chosen with `seed` (all if `n` is at least the
/// length), in their first order.
pub fn sample<T: Clone>(items: &[T], n: usize, seed: u64) -> Vec<T> {
    if n >= items.len() {
        return items.to_vec();
    }
    let mut idx: Vec<usize> = (0..items.len()).collect();
    let mut rng = Rng(seed);
    // A partial Fisher-Yates shuffle.
    for i in 0..n {
        let span = u64::try_from(items.len() - i).unwrap_or(1);
        let j = i + usize::try_from(rng.next() % span).unwrap_or(0);
        idx.swap(i, j);
    }
    let mut pick: Vec<usize> = idx.into_iter().take(n).collect();
    pick.sort_unstable();
    pick.into_iter()
        .filter_map(|i| items.get(i).cloned())
        .collect()
}

/// The number of whole weeks since 1970 (the default seed of a sample).
pub fn week() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs() / (7 * 24 * 3600))
}

/// Changes line `site.line` of `text` as `site` says. `None` if the file
/// has no such line.
pub fn apply(text: &str, site: &Site) -> Option<String> {
    let mut lines: Vec<&str> = text.split('\n').collect();
    let slot = lines.get_mut(site.line.checked_sub(1)?)?;
    *slot = &site.new;
    Some(lines.join("\n"))
}

/// One line of the ledger of surviving mutants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The name of the mutant.
    pub id: String,
    /// Why it survives.
    pub reason: String,
}

/// The path of the ledger, relative to the root.
pub const LEDGER: &str = "proofs/mutants/survivors.txt";

/// Reads the ledger: `ID REASON` on each line; `#` starts a comment line.
pub fn read_ledger(text: &str) -> Result<Vec<Entry>> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (id, reason) = line
            .split_once(char::is_whitespace)
            .with_context(|| format!("{LEDGER}:{}: no reason for `{line}`", i + 1))?;
        out.push(Entry {
            id: id.to_owned(),
            reason: reason.trim().to_owned(),
        });
    }
    Ok(out)
}

/// The end of one mutant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    /// The proofs fail with an error count; the text says where.
    Killed(String),
    /// The proofs pass.
    Survived,
    /// The change does not compile (no error count).
    Invalid,
}

/// How to check a copy of the sources.
pub struct Checker<'a> {
    /// Verus.
    pub verus: &'a Verus,
    /// The `xtask` program (for `lean-verify`).
    pub exe: PathBuf,
}

impl Checker<'_> {
    /// Runs Verus on `lib` in `dir` with `args`. `Some(killed)` with an
    /// error count, `None` with no count (it does not compile) and
    /// `Some(false)` if it verifies.
    fn verus_in(&self, dir: &Path, lib: &str, args: &[String]) -> Result<Option<bool>> {
        let got = self.verus.lib(lib, args).dir(dir).capture()?;
        if got.success() {
            return Ok(Some(false));
        }
        let log = format!("{}{}", got.stdout(), got.stderr());
        Ok(match verus_result(&log)? {
            Some((_, n)) if n > 0 => Some(true),
            _ => None,
        })
    }

    /// Checks the copy `d` for a mutant of `file` (of target `t`).
    ///
    /// Verus verifies an exec function alone: a caller reads only its
    /// `ensures`, never its body. So for a mutant of exec code it verifies
    /// only the module of the file, in the crate of the file. A spec
    /// function is open to all modules and to the link, so for its mutant it
    /// verifies the crate of the file and then the link.
    fn check(
        &self,
        root: &Path,
        t: Target,
        at: (&str, FnKind, Option<&str>),
        d: &Path,
    ) -> Result<End> {
        let (file, kind, func) = at;
        if t == Target::Lean {
            let got = sh::cmd(&self.exe)
                .arg("lean-verify")
                .arg("--dir")
                .arg(d.join("proofs/lean"))
                .dir(root)
                .capture()?;
            if got.success() {
                return Ok(End::Survived);
            }
            let log = format!("{}{}", got.stdout(), got.stderr());
            // Lean gives no count: an error at a line of a Lean file kills.
            // A change that does not type-check (an error in the changed def)
            // is the same for Lean. A failure with no such error (no `lake`,
            // a failed build of the tool) is not a result: it stops the run.
            ensure!(
                log.contains(".lean:"),
                "lean-verify failed with no Lean error:\n{}",
                crate::text::tail(&log, 20)
            );
            return Ok(End::Killed("lean".to_owned()));
        }
        let func = if kind == FnKind::Spec { func } else { None };
        let users = Users {
            krate: users_in(&d.join(t.dir()), t.dir(), func)?,
            link: if t == Target::Link {
                Vec::new()
            } else {
                users_in(&d.join(Target::Link.dir()), Target::Link.dir(), func)?
            },
        };
        for (what, dir, lib, args) in plan(t, file, kind, d, &users) {
            match self.verus_in(&dir, lib, &args)? {
                Some(true) => return Ok(End::Killed(what.to_owned())),
                Some(false) => {}
                None => return Ok(End::Invalid),
            }
        }
        Ok(End::Survived)
    }
}

/// One Verus run of a check: the name of the crate (for the report), the
/// directory, the crate root and the arguments.
type Step = (&'static str, PathBuf, &'static str, Vec<String>);

/// The modules that read a spec function, other than its own module.
#[derive(Default)]
pub struct Users {
    /// The modules of the crate of the target.
    pub krate: Vec<String>,
    /// The own modules of the link (empty for the target `link`).
    pub link: Vec<String>,
}

/// The Verus runs that check a mutant of `file` (of target `t`, not Lean)
/// in the copy `d`, in order. The first run that fails ends the check.
///
/// Verus verifies an exec function alone: a caller reads only its
/// `ensures`. So a mutant of exec code needs only the module of its file.
/// A spec function is open to all modules and to the link: its mutant
/// needs the crate and then the link. But most proofs that read a spec
/// function are in its own module or in the modules that name it
/// (`users`), and an error there is also an error of the whole crate. So
/// these modules go first: most mutants are killed there, in a part of the
/// time of the whole crate. Only a mutant that passes them needs the whole
/// crate and the whole link.
fn plan(t: Target, file: &str, kind: FnKind, d: &Path, users: &Users) -> Vec<Step> {
    let (name, crate_dir, lib) = match t {
        Target::Verified => ("core", d.to_path_buf(), "crates/weft-verified/src/lib.rs"),
        Target::Borrowing => ("borrowing", d.join("proofs/borrowing"), "src/lib.rs"),
        Target::Effects => ("effects", d.join("proofs/effects"), "src/lib.rs"),
        _ => ("link", d.join("proofs/link"), "src/lib.rs"),
    };
    let modules = |ms: Vec<String>| -> Vec<String> {
        ms.into_iter()
            .flat_map(|m| ["--verify-module".to_owned(), m])
            .collect()
    };
    let own = module_of(t.dir(), file);
    let mut steps: Vec<Step> = Vec::new();
    if kind == FnKind::Exec {
        if let Some(m) = own {
            steps.push((name, crate_dir, lib, modules(vec![m])));
            return steps;
        }
    }
    let mut first: Vec<String> = own.into_iter().collect();
    for m in &users.krate {
        if !first.contains(m) {
            first.push(m.clone());
        }
    }
    if !first.is_empty() {
        steps.push((name, crate_dir.clone(), lib, modules(first)));
    }
    let link = || (d.join("proofs/link"), "src/lib.rs");
    if t != Target::Link && !users.link.is_empty() {
        let (ld, ll) = link();
        steps.push(("link", ld, ll, modules(users.link.clone())));
    }
    steps.push((name, crate_dir, lib, Vec::new()));
    if t != Target::Link {
        let (ld, ll) = link();
        steps.push(("link", ld, ll, Vec::new()));
    }
    steps
}

/// The modules of the crate whose sources are in `src` (the directory
/// `dir` of the root) that name `func` as a word. The files in
/// subdirectories and the crate root are left out.
fn users_in(src: &Path, dir: &str, func: Option<&str>) -> Result<Vec<String>> {
    let Some(func) = func else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    let mut names: Vec<String> = Vec::new();
    for e in std::fs::read_dir(src).with_context(|| format!("read {}", src.display()))? {
        let e = e?;
        let name = e.file_name().to_string_lossy().into_owned();
        if Path::new(&name).extension().is_some_and(|x| x == "rs") && e.path().is_file() {
            names.push(name);
        }
    }
    names.sort();
    for name in names {
        let text = fs::read_string(src.join(&name))?;
        if names_word(&text, func) {
            if let Some(m) = module_of(dir, &format!("{dir}/{name}")) {
                out.push(m);
            }
        }
    }
    Ok(out)
}

/// `text` has `word` with no identifier character on each side.
fn names_word(text: &str, word: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(word).any(|(i, _)| {
        let before = text[..i].chars().next_back();
        let after = text[i + word.len()..].chars().next();
        !before.is_some_and(ident) && !after.is_some_and(ident)
    })
}

/// The module path of `file` in the crate whose sources are in `dir`
/// (`a/b.rs` is `a::b`, `a/mod.rs` is `a`). `None` for the root (`lib.rs`).
pub fn module_of(dir: &str, file: &str) -> Option<String> {
    let rel = file.strip_prefix(dir)?.trim_start_matches('/');
    let rel = rel.strip_suffix(".rs")?;
    let rel = rel.strip_suffix("/mod").unwrap_or(rel);
    if rel == "lib" || rel.is_empty() {
        return None;
    }
    Some(rel.replace('/', "::"))
}

/// Copies what target `t` checks to `d`.
fn copy_for(root: &Path, t: Target, d: &Path) -> Result<()> {
    if t == Target::Lean {
        return copy_tree(
            &root.join("proofs/lean"),
            &d.join("proofs/lean"),
            &["mutations"],
        );
    }
    copy_tree(&root.join("proofs"), &d.join("proofs"), &["lean"])?;
    copy_tree(
        &root.join("crates/weft-verified"),
        &d.join("crates/weft-verified"),
        &[],
    )
}

/// The options of a run.
pub struct RunOpts {
    /// The targets.
    pub targets: Vec<Target>,
    /// At most this many mutants of each target (all if `None`).
    pub sample: Option<usize>,
    /// The seed of the sample.
    pub seed: u64,
    /// Only the mutants with these names (all if empty).
    pub only: Vec<String>,
    /// The count of mutants that run at the same time (at least 1). Each
    /// one has its own copy of the sources.
    pub jobs: usize,
    /// Do not verify the sources with no change first. Only for a run
    /// whose caller verified them (a second run of the same sources).
    pub skip_base: bool,
}

/// The counts of a run.
#[derive(Default)]
struct Counts {
    killed: usize,
    survived: usize,
    invalid: usize,
    new: usize,
}

/// Runs one mutant of target `t` in the copy `d`, prints its end and adds
/// it to `n`.
fn run_one(
    root: &Path,
    check: &Checker<'_>,
    t: Target,
    (file, site): &(String, Site),
    d: &Path,
    ledger: &BTreeMap<String, String>,
    n: &std::sync::Mutex<Counts>,
) -> Result<()> {
    if d.exists() {
        std::fs::remove_dir_all(d)?;
    }
    copy_for(root, t, d)?;
    let path = d.join(file);
    let text = fs::read_string(&path)?;
    let changed = apply(&text, site).with_context(|| format!("{}: no line {}", file, site.line))?;
    std::fs::write(&path, changed).with_context(|| format!("write {}", path.display()))?;
    let end = check.check(root, t, (file, site.kind, Some(&site.func)), d)?;
    let line = format!("{}:{}", file, site.line);
    let known = ledger.get(&site.id);
    let msg = match &end {
        End::Killed(by) => format!("{}: killed by {by} ({line})", site.id),
        End::Invalid => format!("{}: invalid, does not compile ({line})", site.id),
        End::Survived => format!(
            "{}: {} ({line}: `{}`)",
            site.id,
            known.map_or_else(
                || "SURVIVES (new)".to_owned(),
                |r| format!("survives, in the ledger: {r}")
            ),
            site.new.trim()
        ),
    };
    {
        let mut c = n.lock().map_err(|_| anyhow!("a job of the run failed"))?;
        match end {
            End::Killed(_) => c.killed += 1,
            End::Invalid => c.invalid += 1,
            End::Survived => {
                c.survived += 1;
                c.new += usize::from(known.is_none());
            }
        }
    }
    println!("{msg}");
    Ok(())
}

/// `cargo xtask proof-mutants run`: runs the mutants and prints the kill
/// rate. Fails if a mutant survives that is not in the ledger.
pub fn run(root: &Path, check: &Checker<'_>, o: &RunOpts) -> Result<()> {
    let ledger: BTreeMap<String, String> = read_ledger(&fs::read_string(root.join(LEDGER))?)?
        .into_iter()
        .map(|e| (e.id, e.reason))
        .collect();
    let work = fs::temp_dir()?;
    let counts = std::sync::Mutex::new(Counts::default());
    for &t in &o.targets {
        let all = target_sites(root, t)?;
        let picked: Vec<(String, Site)> = if o.only.is_empty() {
            sample(&all, o.sample.unwrap_or(usize::MAX), o.seed)
        } else {
            all.into_iter()
                .filter(|(_, s)| o.only.contains(&s.id))
                .collect()
        };
        println!("== {} ({} mutants)", t.dir(), picked.len());
        // The base must verify: else each mutant would look killed.
        if !picked.is_empty() && !o.skip_base {
            let d = work.path().join("base");
            copy_for(root, t, &d)?;
            let base = picked.first().map_or("", |(f, _)| f.as_str());
            ensure!(
                check.check(root, t, (base, FnKind::Spec, None), &d)? == End::Survived,
                "the sources of {} do not verify with no change: fix that first",
                t.dir()
            );
            std::fs::remove_dir_all(&d)?;
        }
        let queue = std::sync::Mutex::new(picked.into_iter());
        let next = || queue.lock().ok().and_then(|mut q| q.next());
        let jobs = o.jobs.max(1);
        std::thread::scope(|sc| -> Result<()> {
            let handles: Vec<_> = (0..jobs)
                .map(|k| {
                    let d = work.path().join(format!("copy{k}"));
                    let (next, ledger, counts) = (&next, &ledger, &counts);
                    sc.spawn(move || -> Result<()> {
                        while let Some(m) = next() {
                            run_one(root, check, t, &m, &d, ledger, counts)?;
                        }
                        if d.exists() {
                            std::fs::remove_dir_all(&d)?;
                        }
                        Ok(())
                    })
                })
                .collect();
            for h in handles {
                h.join()
                    .map_err(|_| anyhow!("a job of the run panicked"))??;
            }
            Ok(())
        })?;
    }
    let n = counts
        .into_inner()
        .map_err(|_| anyhow!("a job of the run failed"))?;
    let valid = n.killed + n.survived;
    let rate = if valid == 0 {
        100.0
    } else {
        #[allow(clippy::cast_precision_loss)]
        let r = n.killed as f64 * 100.0 / valid as f64;
        r
    };
    println!(
        "proof mutants: {} killed, {} survive ({} not in the ledger), {} invalid; kill rate {rate:.1} %",
        n.killed, n.survived, n.new, n.invalid
    );
    ensure!(
        n.new == 0,
        "{} mutants survive that the ledger does not explain",
        n.new
    );
    Ok(())
}

/// `cargo xtask proof-mutants list`: prints each mutant, and the count of
/// each target and operator.
pub fn list(root: &Path, targets: &[Target], verbose: bool) -> Result<()> {
    for &t in targets {
        let all = target_sites(root, t)?;
        let mut by_op: BTreeMap<&str, usize> = BTreeMap::new();
        for (file, s) in &all {
            *by_op.entry(s.op).or_insert(0) += 1;
            if verbose {
                println!("{}  {}:{}  `{}`", s.id, file, s.line, s.new.trim());
            }
        }
        let ops: Vec<String> = by_op.iter().map(|(k, v)| format!("{k} {v}")).collect();
        println!("{}: {} mutants ({})", t.dir(), all.len(), ops.join(", "));
    }
    Ok(())
}

/// `cargo xtask proof-mutants check` (no prover): each mutant applies to
/// its file and changes it, no two mutants have one name, and each entry of
/// the ledger names a mutant that exists (an entry of a changed line is
/// stale).
pub fn check_static(root: &Path) -> Result<()> {
    let mut names: BTreeMap<String, String> = BTreeMap::new();
    let mut bad = 0usize;
    for t in Target::ALL {
        let all = target_sites(root, t)?;
        let mut texts: BTreeMap<String, String> = BTreeMap::new();
        for (file, s) in &all {
            if !texts.contains_key(file) {
                texts.insert(file.clone(), fs::read_string(root.join(file))?);
            }
            let text = texts.get(file).map_or("", String::as_str);
            match apply(text, s) {
                Some(new) if new != text => {}
                _ => {
                    bad += 1;
                    println!("{}: does not change {file}:{}", s.id, s.line);
                }
            }
            if names.insert(s.id.clone(), file.clone()).is_some() {
                bad += 1;
                println!("{}: two mutants have this name", s.id);
            }
        }
        println!("{}: {} mutants", t.dir(), all.len());
    }
    for e in read_ledger(&fs::read_string(root.join(LEDGER))?)? {
        if !names.contains_key(&e.id) {
            bad += 1;
            println!(
                "{LEDGER}: STALE ENTRY {} (no such mutant now): {}",
                e.id, e.reason
            );
        }
    }
    ensure!(bad == 0, "{bad} problems with the generated proof mutants");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const VERUS: &str = r"
use vstd::prelude::*;
verus! {
pub open spec fn spec_ok(a: int, b: int) -> bool {
    &&& 0 <= a < b
    &&& a == b - 1
}

pub proof fn lemma_x(a: int)
    requires
        a < 3,
    ensures
        a <= 3,
{
    assert(a < 3);
}

pub fn run(n: usize) -> (out: bool)
    requires
        n < 10,
    ensures
        out == (n < 5),
{
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
        decreases n - k,
    {
        proof {
            lemma_x(1);
        }
        k += 1;
    }
    v.push(k);
    if !done {
        x = true;
    }
    n < 5
}
} // verus!

#[cfg(test)]
mod tests {
    fn t() { assert!(1 < 2); }
}
";

    fn ops_at(sites: &[Site], line: usize) -> Vec<&str> {
        sites
            .iter()
            .filter(|s| s.line == line)
            .map(|s| s.op)
            .collect()
    }

    #[test]
    fn verus_mutants_are_only_in_exec_and_spec_bodies() {
        let s = verus_sites("f.rs", VERUS);
        // The conjuncts of the spec fn: removal, and the operators.
        assert_eq!(ops_at(&s, 5), ["rel", "rel", "conj"]);
        assert_eq!(ops_at(&s, 6), ["eq", "inc", "conj"]);
        // The proof fn, the clauses, `let`, the loop clauses, the proof
        // block and the tests have none.
        for line in [11, 13, 15, 20, 22, 24, 26, 27, 28, 30, 31, 32, 45] {
            assert!(
                ops_at(&s, line).is_empty(),
                "line {line}: {:?}",
                ops_at(&s, line)
            );
        }
        // The loop condition, statements, a negated `if`, a bool.
        assert_eq!(ops_at(&s, 25), ["rel"]);
        assert_eq!(ops_at(&s, 33), ["stmt"]);
        assert_eq!(ops_at(&s, 35), ["stmt"]);
        assert_eq!(ops_at(&s, 36), ["not"]);
        assert_eq!(ops_at(&s, 37), ["bool", "stmt"]);
        assert_eq!(ops_at(&s, 39), ["rel"]);
        assert!(s.iter().all(|x| x.func == "spec_ok" || x.func == "run"));
    }

    #[test]
    fn names_are_stable_and_unique() {
        let s = verus_sites("f.rs", VERUS);
        let mut ids: Vec<&str> = s.iter().map(|x| x.id.as_str()).collect();
        let n = ids.len();
        ids.sort_unstable();
        ids.dedup();
        assert_eq!(ids.len(), n);
        // A new line above does not change the names.
        let moved = verus_sites("f.rs", &format!("// new\n{VERUS}"));
        let a: Vec<&str> = s.iter().map(|x| x.id.as_str()).collect();
        let b: Vec<&str> = moved.iter().map(|x| x.id.as_str()).collect();
        assert_eq!(a, b);
        assert!(s[0].id.starts_with("f.rs:spec_ok:rel@"));
    }

    /// A signature on more than one line opens its body on its last line
    /// (`) -> bool {`). The body is the spec, and the proof after it gets no
    /// mutants under the name of the spec.
    #[test]
    fn a_body_after_a_signature_on_more_than_one_line() {
        let src = "\
pub open spec fn closed(
    a: int,
    b: int,
) -> bool {
    &&& a < b
    &&& b < 9
}

pub proof fn lemma_closed(a: int)
    requires
        a < 3,
{
    assert(a < 4);
    let x = a < 2;
}
";
        let s = verus_sites("f.rs", src);
        assert!(!s.is_empty());
        for m in &s {
            assert_eq!(m.func, "closed", "{m:?}");
            assert!(m.line == 5 || m.line == 6, "{m:?}");
        }
    }

    /// An assertion on more than one line is ghost until its end, also with
    /// a `by` block that opens on a later line.
    #[test]
    fn an_assertion_on_more_than_one_line_has_no_mutants() {
        let src = "\
fn run(a: u64) -> u64
{
    assert(forall|w: int| w < 3 ==> (w
        < 4 || a == 1));
    proof {
        assert forall|k: int| 0 <= k < 2 implies k
            < 3 by {
            assert(k < 4);
        }
    };
    let b = a + 1;
    b
}
";
        let s = verus_sites("f.rs", src);
        assert!(!s.is_empty());
        for m in &s {
            assert_eq!(m.line, 11, "{m:?}");
        }
    }

    #[test]
    fn a_mutant_changes_its_line() {
        let s = verus_sites("f.rs", VERUS);
        let stmt = s
            .iter()
            .find(|x| x.op == "stmt" && x.line == 35)
            .expect("stmt");
        let out = apply(VERUS, stmt).expect("applies");
        assert!(!out.contains("v.push(k);"));
        assert_eq!(out.lines().count(), VERUS.lines().count());
        assert_eq!(
            apply(
                VERUS,
                &Site {
                    line: 9999,
                    ..stmt.clone()
                }
            ),
            None
        );
    }

    const LEAN: &str = "\
namespace Weft

/-- A doc
comment with a < b. -/
def ok (a b : Nat) : Bool :=
  a < b && b != 0

def pick : Nat → Bool
  | 0 => true
  | _ => false

theorem ok_lt (h : ok a b = true) : a < b := by
  simp [ok] at h
  exact h.1

def lt (a b : Nat) : Bool := a < b
def lt2 (a b : Nat) : a < b + 1 := by omega

end Weft
";

    #[test]
    fn lean_mutants_are_only_in_defs() {
        let s = lean_sites("W.lean", LEAN);
        // A body on the line of the declaration; the signature stays.
        assert_eq!(ops_at(&s, 16), ["rel"]);
        assert!(s
            .iter()
            .filter(|x| x.line == 16)
            .all(|x| x.new.starts_with("def lt (a b : Nat) : Bool :=")));
        assert!(ops_at(&s, 17).is_empty(), "a proof on the line");
        assert_eq!(ops_at(&s, 6), ["rel", "eq", "and"]);
        assert_eq!(ops_at(&s, 9), ["bool"]);
        assert_eq!(ops_at(&s, 10), ["bool"]);
        for line in [4, 12, 13, 14] {
            assert!(ops_at(&s, line).is_empty(), "line {line}");
        }
    }

    #[test]
    fn a_spec_mutant_checks_its_module_and_its_users_first() {
        let d = Path::new("/c");
        let none = Users::default();
        let users = Users {
            krate: vec!["safety".to_owned(), "near".to_owned()],
            link: vec!["eff_link".to_owned()],
        };
        let runs = |t, f, k, u: &Users| -> Vec<(String, String)> {
            plan(t, f, k, d, u)
                .into_iter()
                .map(|(n, _, _, a)| (n.to_owned(), a.join(" ")))
                .collect()
        };
        let m = |n: &str, a: &str| (n.to_owned(), a.to_owned());
        let f = "proofs/effects/src/near.rs";
        assert_eq!(
            runs(Target::Effects, f, FnKind::Exec, &users),
            [m("effects", "--verify-module near")]
        );
        assert_eq!(
            runs(Target::Effects, f, FnKind::Spec, &none),
            [
                m("effects", "--verify-module near"),
                m("effects", ""),
                m("link", "")
            ]
        );
        assert_eq!(
            runs(Target::Effects, f, FnKind::Spec, &users),
            [
                m("effects", "--verify-module near --verify-module safety"),
                m("link", "--verify-module eff_link"),
                m("effects", ""),
                m("link", "")
            ]
        );
        assert_eq!(
            runs(
                Target::Effects,
                "proofs/effects/src/lib.rs",
                FnKind::Spec,
                &none
            ),
            [m("effects", ""), m("link", "")]
        );
        assert_eq!(
            runs(
                Target::Link,
                "proofs/link/src/eff_link.rs",
                FnKind::Spec,
                &none
            ),
            [m("link", "--verify-module eff_link"), m("link", "")]
        );
    }

    #[test]
    fn a_user_names_the_function_as_a_word() {
        assert!(names_word("a near_cap(b)", "near_cap"));
        assert!(names_word("near_cap", "near_cap"));
        assert!(!names_word("v_near_cap(b)", "near_cap"));
        assert!(!names_word("near_caps", "near_cap"));
    }

    #[test]
    fn the_module_of_a_file() {
        let m = |f| module_of("crates/weft-verified/src", f);
        assert_eq!(
            m("crates/weft-verified/src/dataflow.rs").as_deref(),
            Some("dataflow")
        );
        assert_eq!(
            m("crates/weft-verified/src/a/b.rs").as_deref(),
            Some("a::b")
        );
        assert_eq!(m("crates/weft-verified/src/a/mod.rs").as_deref(), Some("a"));
        assert_eq!(m("crates/weft-verified/src/lib.rs"), None);
        assert_eq!(m("other/x.rs"), None);
    }

    #[test]
    fn a_sample_is_fixed_by_its_seed() {
        let items: Vec<usize> = (0..100).collect();
        let a = sample(&items, 10, 7);
        assert_eq!(a, sample(&items, 10, 7));
        assert_ne!(a, sample(&items, 10, 8));
        assert_eq!(a.len(), 10);
        assert!(a.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(sample(&items, 1000, 1).len(), 100);
    }

    #[test]
    fn the_ledger_needs_reasons() -> Result<()> {
        let l = read_ledger("# c\nf.rs:run:stmt@00 equivalent\n")?;
        assert_eq!(l.len(), 1);
        assert_eq!(l[0].reason, "equivalent");
        assert!(read_ledger("f.rs:run:stmt@00\n").is_err());
        Ok(())
    }

    #[test]
    fn the_sources_have_mutants_and_the_ledger_is_current() -> Result<()> {
        let root = path::workspace_root()?;
        check_static(&root)?;
        for t in Target::ALL {
            assert!(!target_sites(&root, t)?.is_empty(), "{}", t.dir());
        }
        Ok(())
    }
}
