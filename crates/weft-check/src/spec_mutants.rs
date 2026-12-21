//! Mutation tests of the Datalog spec (`spec/weft.dl`, ADR 0020).
//!
//! The question: does the spec say what we mean? The corpus
//! (`tests/programs`) states what we mean: each `//~ CODE` marker is an error
//! that we want, and each line with no marker is a line where we want no
//! error. A mutant is the spec with one small change to one rule. A mutant
//! is *killed* if some corpus program gets other markers with it. A mutant
//! that *survives* is a change that no program sees: the premise that it
//! changes is not pinned by an example. Then one of these is true:
//!
//! - a program is missing (add a bad case and a clean case that kill it);
//! - the premise is not necessary (simplify the rule, ADR 0002);
//! - the mutant is equivalent to the spec (another premise implies it). Then
//!   the ledger (`spec/mutants.txt`) gives the reason.
//!
//! # Operators
//!
//! For each rule of the spec ([`mutants`]):
//!
//! - `drop`: remove the rule;
//! - `delN`: remove body literal `N` (from 0);
//! - `negN`: negate body atom `N` (`a` to `!a`, `!a` to `a`);
//! - `flipN`: change comparison `N` (`=` to `!=`, `!=` to `=`);
//! - `freeN.K`: change argument `K` of body atom `N` to `_`, if the argument
//!   is a variable that also occurs at another position of the rule. This
//!   loosens a join (a positive atom) or makes a negation stronger.
//!
//! A mutant that is not a valid Datalog program (a range restriction or a
//! stratification error) is not counted.
//!
//! # The judgment
//!
//! A checker that follows a mutant gives the violations of the mutant. The
//! diagnostics come from the violations and from the evidence of the
//! production checker for the violations that stay ([`mutant_check`]). A
//! violation with no evidence still gets an error (`driver::cover`). The
//! whole pipeline of [`crate::driver::check_analysis_with`] runs: the views
//! of the `ir` pipeline, the refusals and the diagnostics. The result is
//! compared with the markers as `tests/programs` compares it: the error
//! codes on each line (counted), and `stealable` or `pinned` on each task
//! line.

use std::collections::BTreeSet;
use std::fmt::{self, Write as _};
use std::path::Path;
use std::sync::Mutex;

use weft_datalog::{evaluate, CmpOp, EvalOptions, Literal, Program, Rule, Term};
use weft_facts::{FnFacts, Violations};
use weft_sema::{Analysis, Options};
use weft_syntax::diag::Severity;
use weft_syntax::SourceFile;

use crate::bridge::{database, violations};
use crate::driver::{check_analysis_with, Checked};
use crate::rules::{try_check, IllFormedFacts, Report};

/// A change to one rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Op {
    /// Remove the rule.
    Drop,
    /// Remove body literal `N`.
    Del(usize),
    /// Negate body atom `N`.
    Neg(usize),
    /// Change the operator of comparison `N`.
    Flip(usize),
    /// Change argument `K` of body atom `N` to a wildcard.
    Free(usize, usize),
}

impl fmt::Display for Op {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Drop => f.write_str("drop"),
            Self::Del(n) => write!(f, "del{n}"),
            Self::Neg(n) => write!(f, "neg{n}"),
            Self::Flip(n) => write!(f, "flip{n}"),
            Self::Free(n, k) => write!(f, "free{n}.{k}"),
        }
    }
}

/// A mutant of the spec.
#[derive(Clone, Debug)]
pub struct Mutant {
    /// The name of the mutant: `HEAD@HASH:OP`. `HEAD` is the head relation
    /// of the rule, `HASH` is [`rule_hash`] of the text of the rule. So the
    /// name stays the same when other rules change, and changes when the
    /// rule changes.
    pub id: String,
    /// The index of the rule in the spec.
    pub rule: usize,
    /// The line of the rule in the spec.
    pub line: usize,
    /// The change.
    pub op: Op,
    /// The rule after the change (empty for [`Op::Drop`]).
    pub text: String,
    /// The spec with the change.
    pub program: Program,
}

/// The FNV-1a hash (32 bits) of the text of a rule, as 8 hex digits. The
/// hash does not depend on the version of Rust.
pub fn rule_hash(rule: &Rule) -> String {
    let mut h: u32 = 0x811c_9dc5;
    for b in rule.to_string().bytes() {
        h ^= u32::from(b);
        h = h.wrapping_mul(0x0100_0193);
    }
    format!("{h:08x}")
}

/// The number of times that each variable occurs in `rule` (head and body).
fn var_counts(rule: &Rule) -> std::collections::BTreeMap<&str, usize> {
    let mut out = std::collections::BTreeMap::new();
    let body = rule.body.iter().flat_map(|l| match l {
        Literal::Pos(a) | Literal::Neg(a) => a.terms.iter().collect::<Vec<_>>(),
        Literal::Cmp { left, right, .. } => vec![left, right],
    });
    for t in rule.head.terms.iter().chain(body) {
        if let Term::Var(v) = t {
            *out.entry(v.as_str()).or_insert(0) += 1;
        }
    }
    out
}

/// The changes of one rule, with the rule after each change (`None` for
/// [`Op::Drop`]).
fn changes(rule: &Rule) -> Vec<(Op, Option<Rule>)> {
    let mut out = vec![(Op::Drop, None)];
    let counts = var_counts(rule);
    for (n, lit) in rule.body.iter().enumerate() {
        if rule.body.len() > 1 {
            let mut r = rule.clone();
            r.body.remove(n);
            out.push((Op::Del(n), Some(r)));
        }
        let mut r = rule.clone();
        match lit {
            Literal::Pos(a) => {
                r.body[n] = Literal::Neg(a.clone());
                out.push((Op::Neg(n), Some(r)));
            }
            Literal::Neg(a) => {
                r.body[n] = Literal::Pos(a.clone());
                out.push((Op::Neg(n), Some(r)));
            }
            Literal::Cmp { op, left, right } => {
                let op = match op {
                    CmpOp::Eq => CmpOp::Ne,
                    CmpOp::Ne => CmpOp::Eq,
                };
                r.body[n] = Literal::Cmp {
                    op,
                    left: left.clone(),
                    right: right.clone(),
                };
                out.push((Op::Flip(n), Some(r)));
            }
        }
        if let Literal::Pos(a) | Literal::Neg(a) = lit {
            for (k, t) in a.terms.iter().enumerate() {
                let Term::Var(v) = t else {
                    continue;
                };
                if counts.get(v.as_str()).copied().unwrap_or(0) < 2 {
                    continue;
                }
                let mut b = a.clone();
                b.terms[k] = Term::Wildcard;
                let mut r = rule.clone();
                r.body[n] = match lit {
                    Literal::Pos(_) => Literal::Pos(b),
                    _ => Literal::Neg(b),
                };
                out.push((Op::Free(n, k), Some(r)));
            }
        }
    }
    out
}

/// The valid mutants of `spec`, in the order of the rules, and the number of
/// changes that do not give a valid program.
pub fn mutants(spec: &Program) -> (Vec<Mutant>, usize) {
    let mut out = Vec::new();
    let mut invalid = 0;
    for (i, rule) in spec.rules().iter().enumerate() {
        let prefix = format!("{}@{}", rule.head.relation, rule_hash(rule));
        for (op, new) in changes(rule) {
            let text = new.as_ref().map(ToString::to_string).unwrap_or_default();
            let program = spec.with_rule(i, new);
            if program.check().is_err() {
                invalid += 1;
                continue;
            }
            out.push(Mutant {
                id: format!("{prefix}:{op}"),
                rule: i,
                line: rule.loc.line,
                op,
                text,
                program,
            });
        }
    }
    (out, invalid)
}

/// The violations of `program` (the spec or a mutant) on the facts `f`.
///
/// # Errors
///
/// The error of the engine, or a derived value that is not an id of `f`.
pub fn spec_violations(program: &Program, f: &FnFacts) -> Result<Violations, String> {
    let out = evaluate(program, database(f), EvalOptions { provenance: false })
        .map_err(|e| e.to_string())?;
    violations(&out).map_err(|e| e.to_string())
}

/// The check of one body by a checker that follows `program`: the
/// violations of `program`, with the evidence of the production checker for
/// each violation of W0301 and W0405 that stays.
///
/// # Errors
///
/// The production checker does not run on `f`. If `program` does not
/// evaluate, the report has the violations of the production checker; a
/// valid mutant always evaluates.
pub fn mutant_check(program: &Program, f: &FnFacts) -> Result<Report, IllFormedFacts> {
    let mut r = try_check(f)?;
    if let Ok(v) = spec_violations(program, f) {
        r.invalidations
            .retain(|i| v.error.contains(&(i.var, i.used_at)));
        r.conflicts
            .retain(|c| v.task_conflict.contains(&(c.task, c.at)));
        r.violations = v;
    }
    Ok(r)
}

/// What a program shows: the error codes on each line (sorted, with
/// repeats), and `stealable` or `pinned` on each task line.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Marks {
    /// `(line, code)` of each error.
    pub codes: Vec<(usize, String)>,
    /// `(line, word)` of each task closure.
    pub tasks: BTreeSet<(usize, String)>,
}

/// The words of a task line.
const TASK_WORDS: [&str; 2] = ["stealable", "pinned"];

/// The word that starts the codes of the old pipeline in a marker. They do
/// not count (plan stage R3 removed the old pipeline).
const OLD_WORD: &str = "old:";

/// The marks that the markers of `src` want (as `tests/programs`).
pub fn wanted(src: &str) -> Marks {
    let mut m = Marks::default();
    for (i, line) in src.lines().enumerate() {
        let Some(pos) = line.find("//~") else {
            continue;
        };
        let words = line[pos + 3..]
            .split_whitespace()
            .take_while(|w| *w != OLD_WORD);
        for w in words {
            if TASK_WORDS.contains(&w) {
                m.tasks.insert((i + 1, w.to_string()));
            } else {
                m.codes.push((i + 1, w.to_string()));
            }
        }
    }
    m.codes.sort();
    m
}

/// The marks of a check (as `tests/programs`). The task lines count only
/// if `with_tasks`: a program with no task marker does not check them.
fn found(c: &Checked, file: &SourceFile, with_tasks: bool) -> Marks {
    let mut codes: Vec<(usize, String)> = c
        .diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (file.line(d.span), d.code.to_string()))
        .collect();
    codes.sort();
    let mut tasks = BTreeSet::new();
    if with_tasks {
        for (b, r) in c.analysis.bodies.iter().zip(&c.reports) {
            if b.unit != 1 {
                continue;
            }
            for (i, t) in b.facts.tasks.iter().enumerate() {
                let stealable = r.violations.stealable.iter().any(|s| s.index() == i);
                let word = TASK_WORDS[usize::from(!stealable)];
                tasks.insert((file.line(t.span), word.to_string()));
            }
        }
    }
    Marks { codes, tasks }
}

/// One program of the corpus, ready for many checks.
pub struct Case {
    /// The file name.
    pub name: String,
    /// The analysis (before any check).
    analysis: Analysis,
    /// The prelude and the program.
    files: Vec<SourceFile>,
    /// What the markers want.
    want: Marks,
    /// Each body that a check of the program reads (all views), with its
    /// violations under the spec.
    bodies: Vec<(FnFacts, Violations)>,
}

/// Why a corpus program is not a case.
#[derive(Debug)]
pub enum Skip {
    /// The program does not parse or analyze: no check runs.
    NoAnalysis,
    /// The spec does not give the markers of the program (the corpus test
    /// fails too).
    Baseline(Marks, Marks),
    /// The spec does not evaluate on a body.
    Spec(String),
}

impl Case {
    /// Makes a case of the program `src` with file name `name`, checked with
    /// the spec `spec`.
    ///
    /// # Errors
    ///
    /// Why the program is not a case ([`Skip`]).
    pub fn new(name: &str, src: &str, spec: &Program) -> Result<Self, Skip> {
        let opts = Options::from_markers(src);
        let analysis = weft_sema::on_large_stack(|| weft_sema::analyze_source(src, opts).ok())
            .ok_or(Skip::NoAnalysis)?;
        let files = vec![
            SourceFile::new("prelude.wf", weft_sema::PRELUDE_SRC),
            SourceFile::new(name, src),
        ];
        let want = wanted(src);
        let seen: Mutex<Vec<FnFacts>> = Mutex::new(Vec::new());
        let record = |f: &FnFacts| {
            if let Ok(mut s) = seen.lock() {
                s.push(f.clone());
            }
            mutant_check(spec, f)
        };
        let base =
            weft_sema::on_large_stack(|| check_analysis_with(analysis.clone(), &files, &record));
        let file = SourceFile::new(name, src);
        let got = found(&base, &file, !want.tasks.is_empty());
        if got != want {
            return Err(Skip::Baseline(want, got));
        }
        let mut bodies = Vec::new();
        for f in seen.into_inner().unwrap_or_default() {
            let v = spec_violations(spec, &f).map_err(Skip::Spec)?;
            bodies.push((f, v));
        }
        Ok(Self {
            name: name.to_string(),
            analysis,
            files,
            want,
            bodies,
        })
    }

    /// True if the mutant `m` changes the marks of this program.
    pub fn kills(&self, m: &Program) -> bool {
        // If no body that the check reads gets other violations, the check
        // takes the same path and gives the same diagnostics.
        let changed = self
            .bodies
            .iter()
            .any(|(f, v)| spec_violations(m, f).as_ref() != Ok(v));
        if !changed {
            return false;
        }
        let check = |f: &FnFacts| mutant_check(m, f);
        let c = weft_sema::on_large_stack(|| {
            check_analysis_with(self.analysis.clone(), &self.files, &check)
        });
        let file = self
            .files
            .get(1)
            .cloned()
            .unwrap_or_else(|| SourceFile::new(&self.name, ""));
        found(&c, &file, !self.want.tasks.is_empty()) != self.want
    }
}

/// The corpus: the cases of the `.wf` files of some directories.
pub struct Corpus {
    /// The cases.
    pub cases: Vec<Case>,
    /// The programs that are not cases, with the reason.
    pub skipped: Vec<(String, Skip)>,
    /// The programs of a lenient directory whose markers the spec does not
    /// give with the default options (their tests use other options).
    pub lenient: usize,
}

/// The `.wf` files of `dir` and of its subdirectories, sorted.
fn wf_files(dir: &Path) -> std::io::Result<Vec<std::path::PathBuf>> {
    let mut out = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d)? {
            let p = e?.path();
            if p.is_dir() {
                todo.push(p);
            } else if p.extension().is_some_and(|x| x == "wf") {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}

impl Corpus {
    /// Reads the corpus: the programs of each directory of `strict` and of
    /// `lenient` (with their subdirectories), checked with `spec`.
    ///
    /// A program of `strict` whose markers the spec does not give is an
    /// error of the run ([`Skip::Baseline`]). A program of `lenient` with
    /// such markers is left out: its test checks it with other options.
    ///
    /// # Errors
    ///
    /// A directory or a file cannot be read.
    pub fn load(strict: &[&Path], lenient: &[&Path], spec: &Program) -> std::io::Result<Self> {
        let mut c = Self {
            cases: Vec::new(),
            skipped: Vec::new(),
            lenient: 0,
        };
        for (dirs, is_strict) in [(strict, true), (lenient, false)] {
            for dir in dirs {
                for p in wf_files(dir)? {
                    let src = std::fs::read_to_string(&p)?;
                    let name = p.to_string_lossy().into_owned();
                    match Case::new(&name, &src, spec) {
                        Ok(k) => c.cases.push(k),
                        Err(Skip::Baseline(..) | Skip::NoAnalysis) if !is_strict => c.lenient += 1,
                        Err(e) => c.skipped.push((name, e)),
                    }
                }
            }
        }
        Ok(c)
    }

    /// The first case that kills `m`, with the cases in the order `order`
    /// (indexes into [`Corpus::cases`]; the cases that kill most mutants
    /// first make the run fast).
    pub fn killer(&self, m: &Program, order: &[usize]) -> Option<usize> {
        order
            .iter()
            .copied()
            .find(|&i| self.cases.get(i).is_some_and(|c| c.kills(m)))
    }
}

/// The input relations of `spec` (used in a body, with no rule and no fact),
/// with their arity, and the constants of its rules.
fn inputs(spec: &Program) -> (Vec<(String, usize)>, Vec<weft_datalog::Const>) {
    let defined = spec.relations_defined();
    let mut rels = std::collections::BTreeMap::new();
    let mut consts = BTreeSet::new();
    for r in spec.rules() {
        for l in &r.body {
            let terms: Vec<&Term> = match l {
                Literal::Pos(a) | Literal::Neg(a) => {
                    if !defined.contains(a.relation.as_str()) {
                        rels.insert(a.relation.clone(), a.terms.len());
                    }
                    a.terms.iter().collect()
                }
                Literal::Cmp { left, right, .. } => vec![left, right],
            };
            for t in terms {
                if let Term::Const(c) = t {
                    consts.insert(c.clone());
                }
            }
        }
    }
    (rels.into_iter().collect(), consts.into_iter().collect())
}

/// A small deterministic random generator (`SplitMix64`).
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n` (`n > 0`).
    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n.max(1)).unwrap_or(1)).unwrap_or(0)
    }
}

/// The violation tuples of an output, as text.
fn sinks(out: &weft_datalog::Output) -> BTreeSet<String> {
    let mut s = BTreeSet::new();
    for rel in crate::bridge::VIOLATION_RELATIONS
        .iter()
        .chain(&["stealable"])
    {
        for t in out.tuples(rel) {
            s.insert(out.display_tuple(rel, &t));
        }
    }
    s
}

/// Looks for input facts on which `mutant` gives other violations than
/// `spec`, and gives the first such facts in Datalog syntax, made minimal.
///
/// It tries `trials` random small databases from `seed`. Each input relation
/// gets up to four tuples over three symbols and the constants of the rules.
///
/// A survivor with such facts is not equivalent to the spec as Datalog: the
/// corpus lacks a program, or the fact generator never makes such facts (an
/// invariant of the facts that the spec does not state). A survivor with
/// none may be equivalent (a redundant premise), or the facts that tell it
/// apart are too rare for the random search.
pub fn random_witness(
    spec: &Program,
    mutant: &Program,
    trials: usize,
    seed: u64,
) -> Option<String> {
    let (rels, consts) = inputs(spec);
    let mut domain: Vec<weft_datalog::Const> = ["x0", "x1", "x2"]
        .iter()
        .map(|s| weft_datalog::Const::Sym((*s).to_string()))
        .collect();
    domain.extend(consts);
    domain.extend([0, 1].map(weft_datalog::Const::Int));
    let mut rng = Rng(seed);
    for _ in 0..trials {
        let mut text = String::new();
        for (rel, arity) in &rels {
            let n = if *arity == 0 {
                rng.below(2)
            } else {
                rng.below(5)
            };
            for _ in 0..n {
                let args: Vec<String> = (0..*arity)
                    .map(|_| {
                        // Mostly the three symbols, so that joins match.
                        let k = if rng.below(4) == 0 {
                            rng.below(domain.len())
                        } else {
                            rng.below(3)
                        };
                        domain.get(k).map(ToString::to_string).unwrap_or_default()
                    })
                    .collect();
                let _ = writeln!(text, "{rel}({}).", args.join(", "));
            }
        }
        if differs(spec, mutant, &text) {
            return Some(minimize(spec, mutant, &text));
        }
    }
    None
}

/// True if `spec` and `mutant` give other violations on the facts `text`.
fn differs(spec: &Program, mutant: &Program, text: &str) -> bool {
    let load = |t: &str| {
        let mut db = weft_datalog::Database::new();
        db.load_facts(t).ok().map(|_| db)
    };
    let (Some(da), Some(db)) = (load(text), load(text)) else {
        return false;
    };
    let opts = EvalOptions { provenance: false };
    match (evaluate(spec, da, opts), evaluate(mutant, db, opts)) {
        (Ok(a), Ok(b)) => sinks(&a) != sinks(&b),
        _ => false,
    }
}

/// Removes facts of `text` (one line each) while `spec` and `mutant` still
/// give other violations, until no single fact can go.
fn minimize(spec: &Program, mutant: &Program, text: &str) -> String {
    let mut lines: Vec<&str> = text.lines().collect();
    lines.sort_unstable();
    lines.dedup();
    loop {
        let before = lines.len();
        let mut i = 0;
        while i < lines.len() {
            let mut fewer = lines.clone();
            fewer.remove(i);
            if differs(spec, mutant, &fewer.join("\n")) {
                lines = fewer;
            } else {
                i += 1;
            }
        }
        if lines.len() == before {
            break;
        }
    }
    lines.join("\n") + "\n"
}

/// One line of the ledger of surviving mutants: the name, and why it
/// survives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The name of the mutant ([`Mutant::id`]).
    pub id: String,
    /// The reason.
    pub reason: String,
}

/// Reads the ledger: one entry for each line `ID REASON`. Empty lines and
/// lines that start with `#` are comments.
///
/// # Errors
///
/// A line with no reason.
pub fn read_ledger(text: &str) -> Result<Vec<Entry>, String> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (id, reason) = line
            .split_once(char::is_whitespace)
            .ok_or_else(|| format!("line {}: no reason for `{line}`", i + 1))?;
        out.push(Entry {
            id: id.to_string(),
            reason: reason.trim().to_string(),
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use weft_datalog::parse_program;

    fn ids(src: &str) -> (Vec<String>, usize) {
        let p = parse_program(src).expect("parses");
        let (m, bad) = mutants(&p);
        let ids = m
            .iter()
            .map(|m| m.id.split(':').nth(1).unwrap_or_default().to_string())
            .collect();
        (ids, bad)
    }

    #[test]
    fn each_operator_makes_its_mutants() {
        let (ids, bad) = ids("p(X) :- a(X, Y), b(Y), !c(X), X != Y.");
        assert_eq!(
            ids,
            [
                "drop", "free0.1", "del1", "neg1", "free1.0", "del2", "neg2", "free2.0", "del3",
                "flip3"
            ]
        );
        // Each change of `a(X, Y)` that leaves X with no positive atom is not
        // valid: `del0`, `neg0` and `free0.0`.
        assert_eq!(bad, 3, "{ids:?}");
    }

    #[test]
    fn a_variable_that_occurs_once_is_not_freed() {
        let (ids, _) = ids("p(X) :- a(X, Y).");
        assert!(!ids.iter().any(|i| i.starts_with("free")), "{ids:?}");
        assert!(
            !ids.contains(&"del0".to_string()),
            "a rule keeps one literal"
        );
    }

    #[test]
    fn the_name_follows_the_rule_text() {
        let p = parse_program("p(X) :- a(X).\nq(X) :- a(X).").expect("parses");
        let q = parse_program("p(X) :- a(X), b(X).\nq(X) :- a(X).").expect("parses");
        let (mp, _) = mutants(&p);
        let (mq, _) = mutants(&q);
        let qp: Vec<&str> = mp
            .iter()
            .filter(|m| m.rule == 1)
            .map(|m| m.id.as_str())
            .collect();
        let qq: Vec<&str> = mq
            .iter()
            .filter(|m| m.rule == 1)
            .map(|m| m.id.as_str())
            .collect();
        assert_eq!(qp, qq, "a change to another rule keeps the names");
        let pp = mp.iter().find(|m| m.rule == 0).map(|m| m.id.clone());
        let pq = mq.iter().find(|m| m.rule == 0).map(|m| m.id.clone());
        assert_ne!(pp, pq, "a change to the rule changes its names");
    }

    #[test]
    fn markers_give_the_wanted_marks() {
        let m = wanted("a //~ W0301 W0301\nb\nc //~ stealable\nd //~ W0302 old: W0301\n");
        assert_eq!(
            m.codes,
            [
                (1, "W0301".to_string()),
                (1, "W0301".to_string()),
                (4, "W0302".to_string())
            ]
        );
        assert_eq!(m.tasks, BTreeSet::from([(3, "stealable".to_string())]));
    }

    #[test]
    fn the_ledger_needs_a_reason() {
        let l = read_ledger("# c\n\nerror@0a:drop  equivalent: x\n").expect("reads");
        assert_eq!(
            l,
            [Entry {
                id: "error@0a:drop".into(),
                reason: "equivalent: x".into()
            }]
        );
        assert!(read_ledger("error@0a:drop\n").is_err());
    }

    /// A small corpus: a use after a move is killed by dropping its rule,
    /// and a program with no marker keeps the spec.
    #[test]
    fn a_corpus_program_kills_a_mutant_of_its_rule() {
        let spec = crate::bridge::spec();
        let bad =
            "fn main() {\n    let v = Vec.new()\n    let w = v\n    v.push(2)   //~ W0302\n}\n";
        let case = Case::new("bad.wf", bad, spec).unwrap_or_else(|e| panic!("{e:?}"));
        let (all, _) = mutants(spec);
        let drop = all
            .iter()
            .find(|m| m.op == Op::Drop && m.id.starts_with("use_after_move@"))
            .expect("a rule of use_after_move");
        assert!(case.kills(&drop.program));
        assert!(!case.kills(spec), "the spec itself is not a mutant");
    }

    #[test]
    fn random_facts_tell_a_dropped_rule_apart() {
        let spec = parse_program("error(X, Y) :- a(X, Y), !b(Y).\nb(Y) :- c(Y).").expect("parses");
        let (all, _) = mutants(&spec);
        let drop = all
            .iter()
            .find(|m| m.id.starts_with("b@") && m.op == Op::Drop)
            .expect("drop");
        let w = random_witness(&spec, &drop.program, 500, 3).expect("a witness");
        // The witness is minimal: one `a` fact and one `c` fact.
        assert_eq!(w.lines().count(), 2, "{w}");
        assert!(w.contains("a(") && w.contains("c("), "{w}");
        // A change that keeps the meaning has no witness.
        assert_eq!(random_witness(&spec, &spec, 50, 3), None);
    }

    #[test]
    fn a_corpus_reads_strict_and_lenient_directories() -> std::io::Result<()> {
        let spec = crate::bridge::spec();
        let dir = std::env::temp_dir().join(format!("weft-spec-mutants-{}", std::process::id()));
        let (strict, lenient) = (dir.join("strict"), dir.join("lenient/sub"));
        std::fs::create_dir_all(&strict)?;
        std::fs::create_dir_all(&lenient)?;
        let good =
            "fn main() {\n    let v = Vec.new()\n    let w = v\n    v.push(2)   //~ W0302\n}\n";
        let wrong = "fn main() {\n    let v = Vec.new()\n    v.push(2)   //~ W0302\n}\n";
        std::fs::write(strict.join("a.wf"), good)?;
        std::fs::write(strict.join("b.wf"), wrong)?;
        std::fs::write(lenient.join("c.wf"), wrong)?;
        std::fs::write(lenient.join("d.wf"), good)?;
        std::fs::write(lenient.join("notes.txt"), "not a program")?;
        let c = Corpus::load(&[strict.as_path()], &[dir.join("lenient").as_path()], spec)?;
        std::fs::remove_dir_all(&dir)?;
        assert_eq!(c.cases.len(), 2);
        assert_eq!(c.lenient, 1);
        assert_eq!(c.skipped.len(), 1);
        assert!(matches!(c.skipped[0].1, Skip::Baseline(..)));
        let (all, _) = mutants(spec);
        let drop = all
            .iter()
            .find(|m| m.op == Op::Drop && m.id.starts_with("use_after_move@"))
            .expect("a rule of use_after_move");
        let order: Vec<usize> = (0..c.cases.len()).collect();
        assert_eq!(c.killer(&drop.program, &order), Some(0));
        assert_eq!(c.killer(spec, &order), None);
        Ok(())
    }
}
