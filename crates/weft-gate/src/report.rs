//! The run of the gate and its report (plan §2.5 and §2.7).
//!
//! [`run`] checks each program of a manifest, reads the oracle verdicts from
//! the cache ([`verdicts`]), classifies each program (`crate::classify`) and
//! applies the rules of §2.5 with the ledger (`crate::ledger`). The result is
//! a [`Report`]: one [`Row`] for each program, the blockers, and the warnings.
//! [`Report::to_markdown`] gives the text of `target/gate/report.md`.
//!
//! From stage F1 on, one analysis of each program gives both records
//! (`--facts=both`, `crate::snapshot::check_both`). A program out of scope
//! (§2.6) gets its `old` record as its `ir` record. The report gives the
//! coverage: the share of the programs of each set in scope.
//!
//! From stage G6 on, the report also compares the old records with the
//! baseline of the tier ([`Report::compare_baseline`], `crate::baseline`), and
//! an `open` program needs a ledger entry ([`Policy`]).
//!
//! From the Phase R removal on, the `old` records of tier 1 come from the
//! committed baseline ([`run_with_old`]): the old pipeline does not run. The
//! `ir` pipeline checks each program alone (`--facts=ir`). A program with no
//! record in the baseline, or whose text changed, gets its `ir` record as its
//! `old` record: the oracle still checks it (`open`).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;
use std::time::Duration;

use crate::baseline::{self, Comparison};
use crate::classify::{self, Class};
use crate::ledger::{self, Ledger, ReasonClass};
use crate::manifest::{self, Entry, Manifest, Options};
use crate::oracle::{self, Cache, Engine, Verdict};
use crate::snapshot::{self, Kind, Pipeline, Record, Settings};
use crate::Error;

/// The sets of tier 1 in which a `new-fp` program blocks, also with a ledger
/// entry: the corpus, the interpreter programs, the examples and the packages.
pub const STRICT_SETS: [&str; 4] = ["corpus", "interp", "examples", "packages"];

/// The engine whose oracle verdicts classify the programs: the engine of the
/// `ir` pipeline. From stage I5 on it is the IR engine (`tests/gate/oracle-ir.tsv`).
pub const ORACLE_ENGINE: Engine = Engine::Ir;

/// The construct groups of §2.6.
pub const GROUPS: [char; 6] = ['A', 'B', 'C', 'D', 'E', 'F'];

/// The rules that change from one stage to the next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    /// True if an `open` program needs a ledger entry (of class `open`, `edge`
    /// or `open-old`). True from stage G6 on: stage G6 wrote the `open-old`
    /// entries of tier 1. If false, an `open` program with no entry is
    /// reported, but it does not block. Tier 2 uses false: its `open`
    /// programs have no entries yet (see [`Policy::for_tier`]).
    pub open_needs_entry: bool,
}

impl Default for Policy {
    /// The rules of this stage for tier 1.
    fn default() -> Self {
        Self {
            open_needs_entry: true,
        }
    }
}

impl Policy {
    /// The rules of this stage for the tier `tier`.
    ///
    /// Tier 1: [`Policy::default`]. Tier 2: an `open` program with no entry
    /// does not block. Stage G6 gave entries to the `open` programs of tier 1
    /// only; the `open` programs of tier 2 are in its baseline
    /// (`crate::baseline::TIER2`), and the report gives their count.
    pub fn for_tier(tier: u8) -> Self {
        if tier == 1 {
            Self::default()
        } else {
            Self {
                open_needs_entry: false,
            }
        }
    }
}

/// One program to classify.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    /// The record of the `old` pipeline.
    pub old: Record,
    /// The record of the `ir` pipeline.
    pub ir: Record,
    /// The oracle verdict of the engine of the `ir` pipeline.
    pub verdict: Verdict,
    /// The paths that a ledger entry can match: the path of the manifest
    /// entry, its other paths, and (in tier 2) the same paths below
    /// `tests/gate/probes/`.
    pub paths: Vec<String>,
    /// True if the program uses the `ir` pipeline (§2.6).
    pub in_scope: bool,
}

/// The result of one program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    /// The path of the manifest entry.
    pub path: String,
    /// The set of the manifest entry.
    pub set: String,
    /// The class.
    pub class: Class,
    /// The oracle verdict.
    pub verdict: Verdict,
    /// True if the program uses the `ir` pipeline.
    pub in_scope: bool,
    /// True if the `old` pipeline accepts the program.
    pub old_accepts: bool,
    /// The index of the ledger entry that accepts the program, from 0.
    pub entry: Option<usize>,
    /// Why the program blocks the gate, or `None`.
    pub blocker: Option<String>,
    /// A note for the report: the errors of the two sides, or the message of
    /// a record that is not `ok`.
    pub note: String,
}

/// The report of a run of the gate.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    /// Lines for the head of the report (the tier, the interpreter hash).
    pub notes: Vec<String>,
    /// The groups that are on (§2.6). Empty while no group is on.
    pub groups_on: String,
    /// One row for each program, in the order of the manifest.
    pub rows: Vec<Row>,
    /// The blockers: one line for each program that blocks, and for each rule
    /// of the whole run that fails.
    pub blockers: Vec<String>,
    /// The warnings: the stale ledger entries.
    pub warnings: Vec<String>,
    /// The `old` record of each program, in the order of the rows.
    pub records: Vec<Record>,
    /// The ledger entries, for the ledger section of the report: the class,
    /// the finding and the files of each entry.
    pub entries: Vec<(String, String, String)>,
    /// The comparison of the `old` records with the baseline, or `None` if
    /// the run did not compare them.
    pub baseline: Option<Comparison>,
    /// The baseline file of the comparison.
    pub baseline_file: String,
    /// The construct groups that each program uses (§2.6), in the order of
    /// the rows. Empty if the run did not compute them.
    pub used: Vec<weft_sema::Groups>,
}

/// The diagnostics of a record as a short text.
fn errors_text(r: &Record) -> String {
    let errors = classify::errors(r);
    if errors.is_empty() {
        return "accepts".to_string();
    }
    let items: Vec<String> = errors.iter().map(|d| format!("{}@{}", d.0, d.2)).collect();
    items.join(" ")
}

/// The note of a row.
fn note(input: &Input, class: Class) -> String {
    if class == Class::Crash {
        let mut parts = Vec::new();
        if let Some(m) = &input.ir.message {
            parts.push(m.clone());
        }
        parts.extend(input.ir.problems.iter().cloned());
        return parts.join("; ");
    }
    let (o, i) = (errors_text(&input.old), errors_text(&input.ir));
    if o == i {
        o
    } else {
        format!("old: {o}; ir: {i}")
    }
}

impl Report {
    /// Classifies each input and applies the rules of §2.5 with `ledger` and
    /// `policy`.
    pub fn build(inputs: &[Input], ledger: &Ledger, policy: &Policy) -> Self {
        let mut report = Self {
            records: inputs.iter().map(|i| i.old.clone()).collect(),
            entries: ledger
                .entries
                .iter()
                .map(|e| {
                    (
                        e.class.name().to_string(),
                        e.finding.clone().unwrap_or_default(),
                        e.files.join(", "),
                    )
                })
                .collect(),
            ..Self::default()
        };
        let mut used = vec![false; ledger.entries.len()];
        let mut matched = vec![false; ledger.entries.len()];
        for input in inputs {
            let class = classify::classify(&input.old, &input.ir, input.verdict);
            let mut row = Row {
                path: input.old.path.clone(),
                set: input.old.set.clone(),
                class,
                verdict: input.verdict,
                in_scope: input.in_scope,
                old_accepts: classify::errors(&input.old).is_empty(),
                entry: None,
                blocker: None,
                note: note(input, class),
            };
            let candidates: Vec<usize> = ledger
                .entries
                .iter()
                .enumerate()
                .filter(|(_, e)| e.class.program_class().is_some() && e.matches(&input.paths))
                .map(|(k, _)| k)
                .collect();
            for &k in &candidates {
                if let Some(m) = matched.get_mut(k) {
                    *m = true;
                }
            }
            let (entry, blocker) = rule(input, class, &candidates, ledger, *policy);
            if let Some(k) = entry {
                if let Some(u) = used.get_mut(k) {
                    *u = true;
                }
            }
            row.entry = entry;
            if let Some(b) = blocker {
                report
                    .blockers
                    .push(format!("{} {}: {b}", class.name(), row.path));
                row.blocker = Some(b);
            }
            report.rows.push(row);
        }
        report.new_fp_share(ledger);
        for (k, e) in ledger.entries.iter().enumerate() {
            let Some(program_class) = e.class.program_class() else {
                // An `engine` or a `sig` entry: the engine differential or
                // the signature diff checks it.
                continue;
            };
            let label = format!("ledger entry {} ({})", k + 1, e.label());
            if !matched.get(k).copied().unwrap_or(false) {
                report
                    .warnings
                    .push(format!("{label} matches no program of this run"));
            } else if !used.get(k).copied().unwrap_or(false) {
                report.warnings.push(format!(
                    "{label} matches programs, but it accepts none of them (no program of class `{}` or the entry does not cover its codes)",
                    program_class.name()
                ));
            }
        }
        report
    }

    /// The rule of §2.5 on the share of `new-fp` in the probes: at most 0.1 %
    /// of the programs of the probe sets that `old` accepts.
    ///
    /// A row whose entry has the reason class `stricter` and a `signed_by`
    /// (a reviewer agrees that the rule of the ADR is right for the program)
    /// does not count. A row of a precision loss, and a `stricter` row with
    /// no signature, count.
    fn new_fp_share(&mut self, ledger: &Ledger) {
        let probe = |r: &&Row| !STRICT_SETS.contains(&r.set.as_str());
        let signed_stricter = |r: &&Row| {
            r.entry
                .and_then(|k| ledger.entries.get(k))
                .is_some_and(|e| {
                    e.reason_class == Some(ReasonClass::Stricter)
                        && e.signed_by.as_ref().is_some_and(|t| !t.trim().is_empty())
                })
        };
        let new_fp = self
            .rows
            .iter()
            .filter(probe)
            .filter(|r| r.class == Class::NewFp)
            .filter(|r| !signed_stricter(r))
            .count();
        let accepted = self
            .rows
            .iter()
            .filter(probe)
            .filter(|r| r.old_accepts)
            .count();
        if new_fp > 0 && new_fp.saturating_mul(1000) > accepted {
            self.blockers.push(format!(
                "new-fp: {new_fp} programs of the probes are `new-fp`; that is more than 0.1 % of the {accepted} probes that `old` accepts"
            ));
        }
    }

    /// Compares the `old` records of the report with `baseline`, the records
    /// of the file `file` (`crate::baseline::compare`). Each difference is a
    /// blocker. `None` (no file) is a blocker too.
    pub fn compare_baseline(&mut self, baseline: Option<Vec<Record>>, file: &str) {
        self.baseline_file = file.to_string();
        let Some(base) = baseline else {
            let tier = if file == baseline::TIER1 { 1 } else { 2 };
            self.blockers.push(format!(
                "baseline: the file `{file}` does not exist: run `cargo run -p weft-gate --release -- run --tier {tier} --write-baseline`"
            ));
            return;
        };
        let c = baseline::compare(&base, &self.records);
        self.blockers.extend(c.blockers(file));
        self.baseline = Some(c);
    }

    /// The number of programs that each ledger entry accepts, by the index
    /// of the entry.
    pub fn entry_counts(&self) -> Vec<usize> {
        let mut out = vec![0; self.entries.len()];
        for r in &self.rows {
            if let Some(n) = r.entry.and_then(|k| out.get_mut(k)) {
                *n += 1;
            }
        }
        out
    }

    /// True if the gate has no blocker.
    pub fn passes(&self) -> bool {
        self.blockers.is_empty()
    }

    /// The number of programs of each set and class.
    pub fn counts(&self) -> BTreeMap<(String, Class), usize> {
        let mut out = BTreeMap::new();
        for r in &self.rows {
            *out.entry((r.set.clone(), r.class)).or_default() += 1;
        }
        out
    }

    /// The number of programs of each class.
    pub fn class_counts(&self) -> BTreeMap<Class, usize> {
        let mut out = BTreeMap::new();
        for r in &self.rows {
            *out.entry(r.class).or_default() += 1;
        }
        out
    }

    /// The sets, in the order of their first program.
    fn sets(&self) -> Vec<&str> {
        let mut out: Vec<&str> = Vec::new();
        for r in &self.rows {
            if !out.contains(&r.set.as_str()) {
                out.push(&r.set);
            }
        }
        out
    }

    /// The report as Markdown.
    pub fn to_markdown(&self) -> String {
        let mut md = String::from("# Gate report\n\n");
        for n in &self.notes {
            let _ = writeln!(md, "- {n}");
        }
        let verdict = if self.passes() {
            "passes".to_string()
        } else {
            format!("fails: {} blockers", self.blockers.len())
        };
        let _ = writeln!(md, "- programs: {}; the gate {verdict}\n", self.rows.len());

        md.push_str("## Counts\n\n| set |");
        for c in Class::ALL {
            let _ = write!(md, " {} |", c.name());
        }
        md.push_str(" total |\n|---|");
        md.push_str(&"---:|".repeat(Class::ALL.len() + 1));
        md.push('\n');
        let counts = self.counts();
        let mut rows: Vec<(String, Vec<usize>)> = self
            .sets()
            .into_iter()
            .map(|s| {
                let n = Class::ALL
                    .iter()
                    .map(|c| counts.get(&(s.to_string(), *c)).copied().unwrap_or(0))
                    .collect();
                (s.to_string(), n)
            })
            .collect();
        let all = Class::ALL
            .iter()
            .map(|c| self.class_counts().get(c).copied().unwrap_or(0))
            .collect();
        rows.push(("all".to_string(), all));
        for (s, n) in rows {
            let _ = write!(md, "| {s} |");
            for k in &n {
                let _ = write!(md, " {k} |");
            }
            let _ = writeln!(md, " {} |", n.iter().sum::<usize>());
        }

        md.push_str("\n## Coverage\n\n");
        let on = if self.groups_on.is_empty() {
            "none".to_string()
        } else {
            self.groups_on.clone()
        };
        let _ = writeln!(md, "Groups on: {on}.\n");
        md.push_str("| group | on |\n|---|---|\n");
        for g in GROUPS {
            let yes = if self.groups_on.contains(g) {
                "yes"
            } else {
                "no"
            };
            let _ = writeln!(md, "| {g} | {yes} |");
        }
        md.push_str("\n| set | in scope | programs | share |\n|---|---:|---:|---:|\n");
        for s in self.sets() {
            let total = self.rows.iter().filter(|r| r.set == s).count();
            let scope = self
                .rows
                .iter()
                .filter(|r| r.set == s && r.in_scope)
                .count();
            let share = if total == 0 {
                0.0
            } else {
                f64::from(u32::try_from(scope).unwrap_or(u32::MAX)) * 100.0
                    / f64::from(u32::try_from(total).unwrap_or(u32::MAX))
            };
            let _ = writeln!(md, "| {s} | {scope} | {total} | {share:.1} % |");
        }

        self.use_markdown(&mut md);
        self.baseline_markdown(&mut md);
        self.ledger_markdown(&mut md);

        md.push_str("\n## Blockers\n\n");
        if self.blockers.is_empty() {
            md.push_str("None.\n");
        }
        for b in &self.blockers {
            let _ = writeln!(md, "- {b}");
        }
        md.push_str("\n## Warnings\n\n");
        if self.warnings.is_empty() {
            md.push_str("None.\n");
        }
        for w in &self.warnings {
            let _ = writeln!(md, "- {w}");
        }

        md.push_str("\n## Programs that are not `same`\n\n");
        md.push_str("| class | set | path | oracle | ledger | note |\n|---|---|---|---|---|---|\n");
        for r in self.rows.iter().filter(|r| r.class != Class::Same) {
            let entry = r
                .entry
                .map_or_else(String::new, |k| format!("entry {}", k + 1));
            let _ = writeln!(
                md,
                "| {} | {} | `{}` | {} | {entry} | {} |",
                r.class.name(),
                r.set,
                r.path,
                r.verdict.name(),
                cell(&r.note)
            );
        }
        md
    }
}

impl Report {
    /// The section of the groups that the programs use.
    ///
    /// For each stage of the groups (A, AB, ..., ABCDEF), the programs of each
    /// set that use only groups of that stage. It is the coverage of the stage
    /// if the fact generator supports each of its groups.
    fn use_markdown(&self, md: &mut String) {
        if self.used.len() != self.rows.len() {
            return;
        }
        md.push_str("\n## Groups that the programs use\n\n");
        md.push_str("The programs of each set that use only the groups of each stage (§2.6).\n\n");
        let stages: Vec<weft_sema::Groups> = (1..=GROUPS.len())
            .filter_map(|n| {
                let text: String = GROUPS.iter().take(n).collect();
                weft_sema::Groups::parse(&text).ok()
            })
            .collect();
        md.push_str("| set |");
        for g in &stages {
            let _ = write!(md, " {g} |");
        }
        md.push_str(" programs |\n|---|");
        for _ in &stages {
            md.push_str("---:|");
        }
        md.push_str("---:|\n");
        for s in self.sets() {
            let mine: Vec<weft_sema::Groups> = self
                .rows
                .iter()
                .zip(&self.used)
                .filter(|(r, _)| r.set == s)
                .map(|(_, u)| *u)
                .collect();
            let _ = write!(md, "| {s} |");
            for g in &stages {
                let n = mine.iter().filter(|u| g.contains(**u)).count();
                let _ = write!(md, " {n} |");
            }
            let _ = writeln!(md, " {} |", mine.len());
        }
    }

    /// The section on the baseline.
    fn baseline_markdown(&self, md: &mut String) {
        md.push_str("\n## Baseline\n\n");
        let Some(c) = &self.baseline else {
            if self.baseline_file.is_empty() {
                md.push_str("The run did not compare the old records with a baseline.\n");
            } else {
                let _ = writeln!(md, "The baseline `{}` does not exist.", self.baseline_file);
            }
            return;
        };
        let _ = writeln!(
            md,
            "The old records against `{}`: {} programs, {} compared, {} different, {} unknown (a timeout on one side; not compared).",
            self.baseline_file,
            c.programs,
            c.compared,
            c.differences.len(),
            c.unknown.len()
        );
        for d in &c.differences {
            let _ = writeln!(md, "- different: `{}`: {}", d.path, d.what.join("; "));
        }
        for p in &c.unknown {
            let _ = writeln!(md, "- unknown: `{p}`");
        }
    }

    /// The section on the ledger: the programs that each entry accepts, and
    /// the `open` programs with no entry.
    fn ledger_markdown(&self, md: &mut String) {
        md.push_str("\n## Ledger\n\n");
        let open_free = self
            .rows
            .iter()
            .filter(|r| r.class == Class::Open && r.entry.is_none())
            .count();
        let _ = writeln!(md, "`open` programs with no ledger entry: {open_free}.\n");
        if self.entries.is_empty() {
            md.push_str("The ledger has no entry.\n");
            return;
        }
        md.push_str("| entry | class | finding | programs | files |\n|---:|---|---|---:|---|\n");
        for (k, ((class, finding, files), n)) in
            self.entries.iter().zip(self.entry_counts()).enumerate()
        {
            let _ = writeln!(
                md,
                "| {} | {class} | {} | {n} | {} |",
                k + 1,
                cell(finding),
                cell(files)
            );
        }
    }
}

/// The text for one cell of a Markdown table.
fn cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

/// The rule of §2.5 for one program: the ledger entry that accepts it and the
/// reason why it blocks.
fn rule(
    input: &Input,
    class: Class,
    candidates: &[usize],
    ledger: &Ledger,
    policy: Policy,
) -> (Option<usize>, Option<String>) {
    let strict = STRICT_SETS.contains(&input.old.set.as_str());
    match class {
        Class::Same | Class::Fixed => (None, None),
        Class::Crash => (None, Some("the `ir` pipeline crashes".to_string())),
        Class::LostFault => (
            None,
            Some("the `ir` pipeline accepts a program that `old` rejects and the oracle faults on (a regression)".to_string()),
        ),
        Class::NewFp if strict => (
            None,
            Some(format!(
                "a new false positive in the set `{}`",
                input.old.set
            )),
        ),
        _ => {
            let (d_old, d_ir) = (classify::errors(&input.old), classify::errors(&input.ir));
            let codes = if matches!(class, Class::Moved | Class::Changed) {
                classify::changed_codes(&d_old, &d_ir)
            } else {
                Vec::new()
            };
            let all = |d: &[snapshot::Diag]| d.iter().map(|x| x.0.clone()).collect::<Vec<_>>();
            let (all_old, all_ir) = (all(&d_old), all(&d_ir));
            let applicable: Vec<usize> = candidates
                .iter()
                .copied()
                .filter(|&k| {
                    ledger.entries.get(k).is_some_and(|e| {
                        e.class.program_class() == Some(class)
                            && e.accepts_codes(&codes)
                            && e.both_have(&all_old, &all_ir)
                    })
                })
                .collect();
            let complete = applicable
                .iter()
                .copied()
                .find(|&k| ledger.entries.get(k).is_some_and(|e| e.problem().is_none()));
            if let Some(k) = complete {
                return (Some(k), None);
            }
            if let Some((k, e)) = applicable
                .first()
                .and_then(|&k| ledger.entries.get(k).map(|e| (k, e)))
            {
                let why = e.problem().unwrap_or_default();
                return (
                    Some(k),
                    Some(format!("ledger entry {} ({}): {why}", k + 1, e.label())),
                );
            }
            if class == Class::Open && !policy.open_needs_entry {
                return (None, None);
            }
            let need = match class {
                Class::Open => "an entry of class `open` (verdict \"stays\"), `edge` (with an issue) or `open-old`",
                Class::NewFp => "an entry of class `new-fp` with a `reason_class`",
                Class::LostClean => "an entry of class `lost-clean` with `signed_by`",
                Class::Moved => "an entry of class `moved` with a reason",
                _ => "an entry of class `changed` with a reason",
            };
            let codes = if codes.is_empty() {
                String::new()
            } else {
                format!(" for the codes {}", codes.join(", "))
            };
            (
                None,
                Some(format!("the ledger has no entry for it: add {need}{codes}")),
            )
        }
    }
}

/// The oracle verdict of each entry from `cache`, in the order of `entries`.
///
/// # Errors
///
/// Returns [`Error::Stale`] if the cache has no row with the key of an entry
/// (its hash, `engine` and `interp`): the interpreter sources or the programs
/// changed after the last run of the oracle.
pub fn verdicts(
    entries: &[Entry],
    cache: &Cache,
    engine: Engine,
    interp: &str,
) -> Result<Vec<Verdict>, Error> {
    let mut out = Vec::with_capacity(entries.len());
    let mut missing = Vec::new();
    for e in entries {
        match cache.get(&e.hash, engine, interp) {
            Some(row) => out.push(row.verdict),
            None => missing.push(e.path.as_str()),
        }
    }
    if missing.is_empty() {
        return Ok(out);
    }
    let first: Vec<&str> = missing.iter().take(5).copied().collect();
    Err(Error::Stale {
        programs: missing.len(),
        message: format!(
            "the oracle cache `{}` has no verdict for {} programs with the interpreter hash {interp} (the first: {}). The interpreter sources (`{}`) or the programs changed. Run `cargo run -p weft-gate --release -- oracle --engine {} --tier 1` and commit `tests/gate/{}`",
            oracle::cache_name(engine),
            missing.len(),
            first.join(", "),
            oracle::INTERP_SRC,
            engine.name(),
            oracle::cache_name(engine),
        ),
    })
}

/// The settings of [`run`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunSettings {
    /// The number of worker threads of the snapshot (at least 1).
    pub workers: usize,
    /// The time limit of the check of one program.
    pub limit: Duration,
    /// The rules of this stage.
    pub policy: Policy,
    /// True if [`run_tier1`] compares the old records with the committed
    /// baseline. False when the run writes a new baseline.
    pub baseline: bool,
    /// The construct groups that are on in the `ir` pipeline (§2.6). The
    /// default is the default of `weft_sema::Options`; `run --groups` forces
    /// more groups on for a preview report.
    pub groups: weft_sema::Groups,
    /// True if [`run_tier1`] runs the old pipeline for the `old` records
    /// (`--facts=both`). False (the default): the `old` records come from the
    /// committed baseline ([`run_with_old`]).
    pub live_old: bool,
}

impl Default for RunSettings {
    /// One worker for each CPU, the time limit of the snapshot, the rules of
    /// tier 1, and a comparison with the baseline.
    fn default() -> Self {
        Self {
            workers: std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get),
            limit: snapshot::LIMIT,
            policy: Policy::default(),
            baseline: true,
            groups: weft_sema::Options::default().ir_groups,
            live_old: false,
        }
    }
}

/// Runs the gate on the programs of `manifest` below `base`.
///
/// Reads the verdicts of the engine [`ORACLE_ENGINE`] for the interpreter
/// `interp` from `cache` first, so a stale cache stops the run before the
/// snapshot. Then checks each program with both pipelines and the groups
/// `settings.groups` (`snapshot::run_both`). A program out of scope gets its
/// `old` record as its `ir` record. `alias` is a directory
/// such as `tests/gate/probes`: a ledger entry can also name a program by its
/// path below it (for tier 2).
///
/// # Errors
///
/// Returns [`Error::Stale`] for a stale cache and [`Error::Thread`] if the
/// system cannot start a worker thread.
pub fn run(
    base: &Path,
    manifest: Manifest,
    cache: &Cache,
    interp: &str,
    ledger: &Ledger,
    settings: &RunSettings,
    alias: Option<&str>,
) -> Result<Report, Error> {
    run_with_old(base, manifest, cache, interp, ledger, settings, alias, None)
}

/// Runs the gate as [`run`] does, with an optional frozen `old` side.
///
/// With `old` (the records of a committed
/// baseline, by path), the old pipeline does not run: the `ir` pipeline
/// checks each program alone, and the `old` record of a program is its
/// record in `old` if the hash of its text is the same. Else (a new program,
/// or a changed text, or a timeout of the `ir` side) the `old` record is a
/// copy of the `ir` record, so the
/// classes compare nothing and the oracle checks the `ir` verdict.
///
/// # Errors
///
/// As [`run`].
#[allow(clippy::too_many_arguments)]
pub fn run_with_old(
    base: &Path,
    manifest: Manifest,
    cache: &Cache,
    interp: &str,
    ledger: &Ledger,
    settings: &RunSettings,
    alias: Option<&str>,
    old: Option<&BTreeMap<String, Record>>,
) -> Result<Report, Error> {
    let verdicts = verdicts(&manifest.entries, cache, ORACLE_ENGINE, interp)?;
    let paths: Vec<Vec<String>> = manifest
        .entries
        .iter()
        .map(|e| {
            let mut p: Vec<String> = std::iter::once(e.path.clone())
                .chain(e.others.iter().cloned())
                .collect();
            if let Some(a) = alias {
                let more: Vec<String> = p.iter().map(|x| format!("{a}/{x}")).collect();
                p.extend(more);
            }
            p
        })
        .collect();
    let total = manifest.entries.len();
    let snap = Settings {
        pipeline: Pipeline::Ir,
        groups: settings.groups,
        workers: settings.workers.max(1),
        limit: settings.limit,
    };
    snapshot::install_panic_hook();
    let mut records: Vec<Option<snapshot::Both>> = vec![None; total];
    if let Some(old) = old {
        snapshot::snapshot(base, manifest.entries, &snap, |i, mut ir| {
            ir.digest = String::new();
            let mut o = ir.clone();
            // A timeout of the `ir` side compares nothing: the baseline
            // comes from a release build, and a debug build can be slower.
            match old.get(&ir.record.path) {
                Some(r) if r.hash == ir.record.hash && ir.record.kind != Kind::Timeout => {
                    o.record = r.clone();
                    o.record.ms = ir.record.ms;
                }
                _ => o.record.pipeline = Pipeline::Old.name().to_string(),
            }
            let in_scope = !ir.record.diagnostics.iter().any(|d| d.0 == REFUSED);
            let b = snapshot::Both {
                old: o,
                ir,
                in_scope,
                used: weft_sema::Groups::NONE,
            };
            if let Some(slot) = records.get_mut(i) {
                *slot = Some(b);
            }
        })?;
    } else {
        snapshot::run_both(base, manifest.entries, &snap, |i, mut b| {
            // The report reads the records only: the text of the fact digest
            // of each program (its hash is in the record) would hold
            // gigabytes on tier 2.
            b.old.digest = String::new();
            b.ir.digest = String::new();
            if let Some(slot) = records.get_mut(i) {
                *slot = Some(b);
            }
        })?;
    }
    let mut inputs = Vec::with_capacity(total);
    let mut used = Vec::with_capacity(total);
    let mut not_ok = BTreeMap::<Kind, usize>::new();
    for ((record, verdict), paths) in records.into_iter().zip(verdicts).zip(paths) {
        let Some(both) = record else {
            continue;
        };
        if both.old.record.kind != Kind::Ok {
            *not_ok.entry(both.old.record.kind).or_default() += 1;
        }
        used.push(both.used);
        inputs.push(Input {
            old: both.old.record,
            ir: both.ir.record,
            verdict,
            paths,
            in_scope: both.in_scope,
        });
    }
    let mut report = Report::build(&inputs, ledger, &settings.policy);
    report.groups_on = settings.groups.to_string();
    report.used = used;
    report.notes.push(format!(
        "oracle: the `{}` engine, interpreter hash {interp}",
        ORACLE_ENGINE.name()
    ));
    let in_scope = inputs.iter().filter(|i| i.in_scope).count();
    report.notes.push(format!(
        "the `ir` pipeline: {in_scope} of {} programs in scope; a program out of scope gets its `old` record as its `ir` record",
        inputs.len()
    ));
    report.notes.push(format!(
        "time limit of a check: {} s, {} workers",
        settings.limit.as_secs(),
        snap.workers
    ));
    let kinds: Vec<String> = not_ok
        .iter()
        .map(|(k, n)| format!("{n} {}", k.name()))
        .collect();
    if !kinds.is_empty() {
        let why = if not_ok.contains_key(&Kind::Timeout) {
            " (a debug build is slower, so it can give more timeouts)"
        } else {
            ""
        };
        report.notes.push(format!(
            "records that are not `ok`: {}{why}",
            kinds.join(", ")
        ));
    }
    Ok(report)
}

/// The code of the refusal of the `ir` pipeline (W0708, ADR 0016): a program
/// with it is not in scope.
const REFUSED: &str = "W0708";

/// Runs the gate on tier 1 of the repository `repo`: the manifest of the
/// tier-1 roots, the committed oracle cache of [`ORACLE_ENGINE`]
/// (`tests/gate/oracle-ir.tsv`), and
/// the ledger [`ledger::LEDGER`].
///
/// With `settings.live_old`, the old pipeline gives the `old` records, and
/// if `settings.baseline` is true the function also compares them with the
/// committed baseline [`baseline::TIER1`]. Else the `old` records come from
/// that baseline ([`run_with_old`]), and a missing baseline is an error.
///
/// # Errors
///
/// Returns the errors of [`run`], and an error if the manifest, the cache or
/// the ledger cannot be read.
pub fn run_tier1(repo: &Path, settings: &RunSettings) -> Result<Report, Error> {
    let m = manifest::build(
        repo,
        &manifest::tier1_roots(),
        Options {
            exclude_copies: false,
        },
    )?;
    let file = repo
        .join("tests/gate")
        .join(oracle::cache_name(ORACLE_ENGINE));
    let text = std::fs::read_to_string(&file).map_err(|e| Error::io(&file, e))?;
    let cache = Cache::from_tsv(&text)?;
    let interp = oracle::interp_hash(repo)?;
    let ledger = Ledger::read(&repo.join(ledger::LEDGER))?;
    if !settings.live_old {
        let file = repo.join(baseline::TIER1);
        let Some(base) = baseline::read(&file)? else {
            return Err(Error::io(
                &file,
                std::io::Error::new(
                    std::io::ErrorKind::NotFound,
                    "the committed baseline gives the `old` records of tier 1",
                ),
            ));
        };
        let old: BTreeMap<String, Record> = base.into_iter().map(|r| (r.path.clone(), r)).collect();
        let mut report = run_with_old(
            repo,
            m,
            &cache,
            &interp,
            &ledger,
            settings,
            None,
            Some(&old),
        )?;
        report.notes.insert(
            0,
            format!(
                "tier 1; the `old` records come from `{}` (the old pipeline does not run)",
                baseline::TIER1
            ),
        );
        return Ok(report);
    }
    let mut report = run(repo, m, &cache, &interp, &ledger, settings, None)?;
    report.notes.insert(0, "tier 1".to_string());
    if settings.baseline {
        let base = baseline::read(&repo.join(baseline::TIER1))?;
        report.compare_baseline(base, baseline::TIER1);
    }
    Ok(report)
}
