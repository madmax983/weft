//! The `weft` command as a library, so tests can call each command.

pub mod package;

use std::fmt::Write as _;
use std::path::Path;
use weft_syntax::diag::Code;

use anyhow::{bail, Context, Result};
use weft_check::{agreement, bridge, check_analysis, codes, proof, Checked};
use weft_datalog::{evaluate, parse_program_named, EvalOptions};
use weft_interp::{RunOptions, RuntimeError};
use weft_sema::Groups;
use weft_syntax::diag::{Diagnostic, Severity};

use crate::package::{load, package_diags, Package, Profile, SyntaxError};

/// The usage text.
pub const USAGE: &str = "\
usage: weft <command> [options] PATH

commands:
  check   [PROFILE] [GROUPS] [--json] [--explain] [--reasons] [PROOF] PATH
                                                                 check a file or a package
  run     [PROFILE] [GROUPS] [RUN] PATH                           check, then run `fn main`
  test    [PROFILE] [GROUPS] [RUN] PATH                           check, then run the test blocks
  facts   [PROFILE] [GROUPS] [--model|--frame] PATH [FUNCTION]    print the facts in Datalog syntax
  ir      [PROFILE] [--json] PATH [FUNCTION]                     print the core IR (docs/ir.md)
  agree   [PROFILE] [GROUPS] PATH                                 compare the checker with spec/weft.dl
  lint    [PROFILE] [GROUPS] --rules RULES.dl PATH                run user lint rules over the facts
  explain CODE                                                   explain a diagnostic code
  deps    PATH                                                   check dependency authority: effects and foreign code
  spec                                                           print spec/weft.dl
  help    [COMMAND]                                              print this text

PROFILE is --lib or --bin, and --no-runtime or --runtime. A single file sets
its profile with marker lines: `// weft: library` and `// weft: no-runtime`.
A package sets it in weft.toml. A flag wins over both.

The checker uses the facts of the core IR (docs/plan/core-ir.md 2.6). It
refuses a program with a construct that the facts do not model (W0708), and
a note tells why. GROUPS is --groups=LETTERS (for example --groups=A): the
construct groups that are on (A to F, in order). Each construct group that
the program uses must be on, else the checker refuses the program. Each
group (A to F) is on by default.
`check --reasons` writes a note for each reason why the ir pipeline does not
check the program in full: each body that it does not support and each
construct with no full facts, not only the first one.

PROOF is [--proof-coverage] [--require-proof]. They run the two proof
certificates of track P on each body that the checker checks: the borrowing
certificate of W0301 (the verified embedding check, with the gen sets of the
checker) and the effects certificate of W0302, W0501, W0502, W0503, W0601 and
W0602 (the verified effects check). A body is proved when both certificates
hold. --proof-coverage prints the status of each function (proved, or
unproved and why) and a summary with the count for each certificate.
--require-proof makes each function with a body that has no proof an error
(W0709). A body where the checker accepts the rules of a certificate but the
certificate fails is a disagreement: a bug of the checker or of the glue.
Without these options the certificates do not run, because they build the IR
and the facts again.

`facts --model` also prints, after the facts of each body, each tuple that
spec/weft.dl derives on them (the stratified model). The Lean evaluator of
Track M compares its model with it (`cargo xtask spec-agree`).
`facts --frame` prints the JSON form of the IR that the facts are of (one
line), then for each component its facts and the tables that map the IR to
them (frame_node, frame_owner, frame_root, frame_reached). The Lean relation FactsOf of
Track M reads them (`cargo xtask facts-of`).

RUN is [--seed N] [--workers N] [--quantum N] [--unchecked] [--oracle]
[--fact-oracle] [--ir-trace].
`run` and `test` do not run a program that has errors, unless --unchecked is given.
--seed (default 0) and --workers (1 to 1024, default 4) set the deterministic scheduler.
--quantum (default 1000) is the number of steps before a loop back edge yields to
the scheduler. The differential test of the Lean machine (Track M) sets it high.
--oracle turns on strict run-time checks: a dangling reference, a moved `Vec`
buffer, a linear leak, a data race and a stealable task that reaches a
nonportable value are run-time errors.
--fact-oracle runs the core IR and checks the facts of the ir pipeline on the
run (docs/ir.md 8.5): each step follows an edge of the facts, and the facts of
each node cover the references, frees, changes, moves and aborts of the run.
A read of a freed cell must have a W0301 error in the facts (C6). With --oracle
too, a change of the length of a `Vec` frees its old buffer, so C6 sees a read
through a reference into it.
A failure is a run-time error; a note gives what the oracle checked.
--ir-trace writes the IR location of each step of each frame to standard error.
The interpreter runs the core IR (docs/ir.md 8.1). A program with a body that
has no IR (a type error, an error in a declaration, W0303) does not run: the
error tells why. The checker rejects these programs.

Exit codes: 0 on success; 1 when the program has errors or fails; 2 on a usage
error or a file that cannot be read. With --unchecked, the exit code of `run`
and `test` shows only the run.
";

/// The most virtual workers of `run` and `test`.
pub const MAX_WORKERS: usize = 1024;

/// The output of a command.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Output {
    /// The text for standard output.
    pub text: String,
    /// The text for standard error.
    pub stderr: String,
    /// The exit code: 0 is success, 1 means the program has errors or failed.
    pub code: u8,
}

/// Command-line flags.
#[derive(Clone, Debug, Default)]
struct Flags {
    profile: Profile,
    json: bool,
    model: bool,
    frame: bool,
    explain: bool,
    reasons: bool,
    proof_coverage: bool,
    require_proof: bool,
    unchecked: bool,
    oracle: bool,
    fact_oracle: bool,
    ir_trace: bool,
    rules: Option<String>,
    seed: Option<u64>,
    workers: Option<usize>,
    quantum: Option<u64>,
    groups: Groups,
    positional: Vec<String>,
    /// The options as given, for the check that the command takes them.
    given: Vec<String>,
}

/// The profile options.
const PROFILE: [&str; 4] = ["--lib", "--bin", "--no-runtime", "--runtime"];

/// Returns the options that a command takes, or `None` for an unknown command.
fn options_of(cmd: &str) -> Option<Vec<&'static str>> {
    let own: &[&str] = match cmd {
        "check" => &[
            "--json",
            "--explain",
            "--reasons",
            "--proof-coverage",
            "--require-proof",
            "--groups",
        ],
        "run" | "test" => &[
            "--seed",
            "--workers",
            "--quantum",
            "--unchecked",
            "--oracle",
            "--fact-oracle",
            "--ir-trace",
            "--groups",
        ],
        "lint" => &["--rules", "--groups"],
        "facts" => &["--groups", "--model", "--frame"],
        "agree" => &["--groups"],
        "ir" => &["--json"],
        "explain" | "deps" | "spec" | "help" | "--help" | "-h" => return Some(Vec::new()),
        _ => return None,
    };
    Some(PROFILE.iter().chain(own).copied().collect())
}

/// Returns the positional arguments of a command: the names of the arguments
/// that it needs, then the names of the arguments that it can take.
fn positional_of(cmd: &str) -> (&'static [&'static str], &'static [&'static str]) {
    match cmd {
        "check" | "run" | "test" | "agree" | "lint" | "deps" => (&["PATH"], &[]),
        "facts" | "ir" => (&["PATH"], &["FUNCTION"]),
        "explain" => (&["CODE"], &[]),
        "help" | "--help" | "-h" => (&[], &["COMMAND"]),
        _ => (&[], &[]),
    }
}

/// Checks the number of positional arguments of a command.
fn check_positional(cmd: &str, given: &[String]) -> Result<()> {
    let (needs, can) = positional_of(cmd);
    if let Some(name) = needs.get(given.len()) {
        bail!("`{cmd}` needs a {name}; see `weft help`");
    }
    let max = needs.len() + can.len();
    if let Some(extra) = given.get(max) {
        let takes = match (max, can.is_empty()) {
            (0, _) => "takes no arguments".to_string(),
            (1, true) => "takes 1 argument".to_string(),
            (n, true) => format!("takes {n} arguments"),
            (1, false) => "takes at most 1 argument".to_string(),
            (n, false) => format!("takes at most {n} arguments"),
        };
        bail!(
            "`{cmd}` {takes}, found {}: `{extra}` is extra; see `weft help`",
            given.len()
        );
    }
    Ok(())
}

/// Reads the number after an option.
fn number<T: std::str::FromStr>(it: &mut std::slice::Iter<'_, String>, opt: &str) -> Result<T> {
    let v = it.next().with_context(|| format!("{opt} needs a number"))?;
    v.parse()
        .ok()
        .with_context(|| format!("{opt} needs a number, found `{v}`"))
}

/// Reads the value of `--groups`.
fn groups(v: Option<&str>) -> Result<Groups> {
    let v = v.context("--groups needs construct groups from A to F")?;
    Groups::parse(v).map_err(|e| {
        anyhow::anyhow!("--groups needs construct groups from A to F, found `{v}`: {e}")
    })
}

fn flags(args: &[String]) -> Result<Flags> {
    let mut f = Flags {
        groups: weft_sema::DEFAULT_GROUPS,
        ..Flags::default()
    };
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--lib" => f.profile.library = Some(true),
            "--bin" => f.profile.library = Some(false),
            "--no-runtime" => f.profile.no_runtime = Some(true),
            "--runtime" => f.profile.no_runtime = Some(false),
            "--json" => f.json = true,
            "--model" => f.model = true,
            "--frame" => f.frame = true,
            "--explain" => f.explain = true,
            "--reasons" => f.reasons = true,
            "--proof-coverage" => f.proof_coverage = true,
            "--require-proof" => f.require_proof = true,
            "--unchecked" => f.unchecked = true,
            "--oracle" => f.oracle = true,
            "--fact-oracle" => f.fact_oracle = true,
            "--ir-trace" => f.ir_trace = true,
            "--rules" => f.rules = Some(it.next().context("--rules needs a file")?.clone()),
            "--seed" => f.seed = Some(number(&mut it, "--seed")?),
            "--quantum" => {
                let q: u64 = number(&mut it, "--quantum")?;
                if q == 0 {
                    bail!("--quantum needs a number from 1");
                }
                f.quantum = Some(q);
            }
            "--groups" => f.groups = groups(it.next().map(String::as_str))?,
            s if s.starts_with("--groups=") => {
                f.groups = groups(s.strip_prefix("--groups="))?;
                f.given.push("--groups".into());
                continue;
            }
            "--workers" => {
                let v = it.next().context("--workers needs a number")?;
                match v.parse::<usize>() {
                    Ok(n) if (1..=MAX_WORKERS).contains(&n) => f.workers = Some(n),
                    _ => bail!("--workers needs a number from 1 to {MAX_WORKERS}, found `{v}`"),
                }
            }
            s if s.starts_with("--") => bail!("unknown option `{s}`"),
            s => {
                f.positional.push(s.to_string());
                continue;
            }
        }
        f.given.push(a.clone());
    }
    Ok(f)
}

/// Runs one command on a thread with a [`weft_sema::STACK`] stack. The output
/// of a Weft program stays in [`Output`].
pub fn run(args: &[String]) -> Result<Output> {
    on_large_stack(args, false)
}

/// Runs one command, and writes the output of a Weft program at once.
///
/// `weft run` and `weft test` write to the process standard output and
/// standard error while the program runs, so the log of a test comes before
/// its result line.
pub fn run_live(args: &[String]) -> Result<Output> {
    on_large_stack(args, true)
}

/// Runs one command on a thread with a [`weft_sema::STACK`] stack
/// ([`weft_sema::on_large_stack`]). Sema, the checker and the interpreter use
/// the same thread.
fn on_large_stack(args: &[String], live: bool) -> Result<Output> {
    weft_sema::on_large_stack(|| run_with(args, live))
}

fn run_with(args: &[String], live: bool) -> Result<Output> {
    let Some((cmd, rest)) = args.split_first() else {
        return Ok(Output {
            text: USAGE.into(),
            code: 2,
            ..Output::default()
        });
    };
    let cmd = cmd.as_str();
    let Some(takes) = options_of(cmd) else {
        bail!("unknown command `{cmd}`\n{USAGE}");
    };
    let f = flags(rest)?;
    if let Some(o) = f.given.iter().find(|o| !takes.contains(&o.as_str())) {
        bail!("`{cmd}` does not take {o}; see `weft help`");
    }
    check_positional(cmd, &f.positional)?;
    if let ("help" | "--help" | "-h", Some(c)) = (cmd, f.positional.first()) {
        if options_of(c).is_none() {
            bail!("unknown command `{c}`\n{USAGE}");
        }
    }
    let out = match cmd {
        "check" => check(&f),
        "run" => run_main(&f, live),
        "test" => run_tests(&f, live),
        "facts" => facts(&f),
        "ir" => ir(&f),
        "agree" => agree(&f),
        "lint" => lint(&f),
        "explain" => explain(&f),
        "deps" => deps(&f),
        "spec" => Ok(Output {
            text: bridge::SPEC_SRC.into(),
            ..Output::default()
        }),
        _ => Ok(Output {
            text: USAGE.into(),
            ..Output::default()
        }),
    };
    // A file that does not parse is an error of the program, not of the usage.
    out.or_else(|e| match e.downcast::<SyntaxError>() {
        Ok(s) => Ok(syntax_output(cmd, &f, &s)),
        Err(e) => Err(e),
    })
}

/// The output for a file that does not parse: W0001, and exit code 1.
fn syntax_output(cmd: &str, f: &Flags, s: &SyntaxError) -> Output {
    let mut out = Output {
        code: 1,
        ..Output::default()
    };
    if cmd != "check" {
        out.stderr = s.diag.render(&s.file);
    } else if f.json {
        out.text = format!("{}\n", diag_json_in(Some(&s.file), &s.diag));
    } else {
        out.text = s.diag.render(&s.file);
        let _ = writeln!(
            out.text,
            "{}: 1 error(s), 0 function(s) checked",
            f.positional.first().map_or("", String::as_str)
        );
    }
    out
}

/// Returns the first positional argument. [`check_positional`] makes sure
/// that a command that needs it has it.
fn path_arg(f: &Flags) -> Result<&str> {
    f.positional
        .first()
        .map(String::as_str)
        .context("missing PATH; see `weft help`")
}

/// Loads, analyzes and checks a file or a package with the default
/// construct groups. The flags win over the options of the manifest or of
/// the file markers.
pub fn check_path(path: &Path, profile: Profile) -> Result<(Package, Checked)> {
    check_path_with(path, profile, weft_sema::DEFAULT_GROUPS)
}

/// Loads, analyzes and checks a file or a package with the construct groups
/// `groups` of the `ir` pipeline (plan §2.6).
pub fn check_path_with(
    path: &Path,
    profile: Profile,
    groups: Groups,
) -> Result<(Package, Checked)> {
    let pkg = load(path)?;
    let opts = weft_sema::Options {
        ir_groups: groups,
        ..pkg.options(profile)
    };
    let analysis = weft_sema::analyze(&pkg.units, opts);
    let mut checked = check_analysis(analysis, &pkg.files);
    finish_diags(&pkg, &mut checked);
    Ok((pkg, checked))
}

/// Adds the diagnostics of the package and of the file markers, and sorts.
fn finish_diags(pkg: &Package, checked: &mut Checked) {
    checked.diags.extend(package_diags(pkg, &checked.analysis));
    checked.diags.extend(pkg.marker_diags());
    checked
        .diags
        .sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
}

/// Checks the program of the flags with their construct groups. Returns the
/// package, the check, and the note of the refusal of the `ir` pipeline, if
/// any (empty otherwise).
fn check_flags(f: &Flags) -> Result<(Package, Checked, String)> {
    let path = Path::new(path_arg(f)?);
    let (pkg, c) = check_path_with(path, f.profile, f.groups)?;
    // A rejected program with a construct that the facts do not model gets
    // a W0708 of the function, with the reason in its message, and no note.
    let note = c
        .analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.as_ref())
        .filter(|_| c.refused())
        .map_or_else(String::new, |why| {
            format!("note: the checker refuses the program (W0708): {why}\n")
        });
    Ok((pkg, c, note))
}

/// The notes of `weft check --reasons` (plan stage R0z, Z0): each reason
/// why the `ir` pipeline does not check the program in full, not only the
/// first one ([`weft_sema::factgen::reasons`]). A program with no reason
/// gets the note "no reason".
fn reasons_notes(f: &Flags, pkg: &Package) -> String {
    let opts = weft_sema::Options {
        ir_groups: f.groups,
        ..pkg.options(f.profile)
    };
    let a = weft_sema::analyze(&pkg.units, opts);
    let list = weft_sema::factgen::reasons(&a, f.groups, opts.no_runtime);
    let mut out = String::new();
    if list.is_empty() {
        out.push_str("note: --reasons: no reason\n");
    }
    for r in list {
        let _ = writeln!(out, "note: --reasons: {r}");
    }
    out
}

fn render(pkg: &Package, d: &Diagnostic) -> String {
    pkg.files.get(d.unit).map_or_else(
        || format!("{}[{}]: {}\n", "error", d.code, d.message),
        |f| d.render(f),
    )
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Writes one diagnostic as a JSON object, for coding agents.
pub fn diag_json(pkg: &Package, d: &Diagnostic) -> String {
    diag_json_in(pkg.files.get(d.unit), d)
}

/// Writes one diagnostic in `file` as a JSON object.
fn diag_json_in(file: Option<&weft_syntax::SourceFile>, d: &Diagnostic) -> String {
    let (line, col) = file.map_or((0, 0), |f| f.line_col(d.span.lo));
    let name = file.map_or_else(String::new, |f| f.name_at(d.span.lo).to_string());
    // A note with a location keeps its line, as the text form shows it.
    let notes: Vec<String> = d
        .notes
        .iter()
        .map(|n| match (n.span, file) {
            (Some(s), Some(f)) => format!(
                "{{\"text\":{},\"line\":{}}}",
                json_escape(&n.text),
                f.line_col(s.lo).0
            ),
            _ => format!("{{\"text\":{}}}", json_escape(&n.text)),
        })
        .collect();
    let sev = if d.severity == Severity::Error {
        "error"
    } else {
        "warning"
    };
    format!(
        "{{\"code\":{},\"severity\":\"{sev}\",\"message\":{},\"file\":{},\"line\":{line},\"column\":{col},\"notes\":[{}]}}",
        json_escape(d.code.as_str()),
        json_escape(&d.message),
        json_escape(&name),
        notes.join(",")
    )
}

fn check(f: &Flags) -> Result<Output> {
    let path = Path::new(path_arg(f)?);
    let (pkg, mut c, note) = check_flags(f)?;
    let mut stderr = note;
    if f.reasons {
        stderr.push_str(&reasons_notes(f, &pkg));
    }
    // The proof certificates run only on request: they build the IR again.
    let cov = (f.proof_coverage || f.require_proof).then(|| proof::coverage(&c));
    if let (true, Some(cov)) = (f.require_proof, &cov) {
        c.diags.extend(proof::refusals(cov));
        c.diags
            .sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
    }
    let mut text = String::new();
    for d in &c.diags {
        if f.json {
            text.push_str(&diag_json(&pkg, d));
            text.push('\n');
        } else {
            text.push_str(&render(&pkg, d));
        }
    }
    if f.explain {
        for (i, b) in c.analysis.bodies.iter().enumerate() {
            let Some(file) = pkg.files.get(b.unit) else {
                continue;
            };
            let line_of = |o: u32| file.line_col(o).0;
            let ex = bridge::explain(&b.facts, &line_of).map_err(|e| anyhow::anyhow!("{e}"))?;
            for e in ex {
                // The diagnostic that reports the fact of this body
                // (`Diagnostic::facts`).
                let key = bridge::body_key(i, &e.key);
                let diag = c
                    .diags
                    .iter()
                    .find(|d| d.unit == b.unit && d.facts.contains(&key))
                    .map(|d| (d, file.line_col(d.span.lo)));
                if f.json {
                    let link = diag.map_or_else(
                        || "null".to_string(),
                        |(d, (line, col))| {
                            format!(
                                "{{\"code\":{},\"line\":{line},\"column\":{col}}}",
                                json_escape(d.code.as_str())
                            )
                        },
                    );
                    let _ = writeln!(
                        text,
                        "{{\"derivation\":{},\"function\":{},\"diagnostic\":{link}}}",
                        e.json,
                        json_escape(&b.facts.name)
                    );
                } else {
                    let link = diag.map_or_else(String::new, |(d, (line, _))| {
                        let sev = if d.severity == Severity::Error {
                            "error"
                        } else {
                            "warning"
                        };
                        format!(", for {sev}[{}] at line {line}", d.code)
                    });
                    let _ = write!(
                        text,
                        "derivation of {} in `{}`{link}:\n{}",
                        e.fact, b.facts.name, e.tree
                    );
                }
            }
        }
    }
    if let (true, Some(cov)) = (f.proof_coverage, &cov) {
        text.push_str(&coverage_text(cov, f.json));
    }
    if !f.json {
        let errors = c
            .diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count();
        let _ = writeln!(
            text,
            "{}: {errors} error(s), {} function(s) checked",
            path.display(),
            c.analysis.bodies.len()
        );
    }
    Ok(Output {
        text,
        stderr,
        code: u8::from(!c.ok()),
    })
}

/// The most reasons that the summary of `--proof-coverage` shows.
const TOP_REASONS: usize = 5;

/// The text of `weft check --proof-coverage`: one line for each function,
/// then the summary. With `json`, one JSON object for each line.
fn coverage_text(cov: &proof::Coverage, json: bool) -> String {
    use proof::Cert;
    let mut out = String::new();
    for fp in &cov.functions {
        let (proved, all) = (fp.proved_bodies(), fp.bodies.len());
        let (borrowing, effects) = (fp.proved_by(Cert::Borrowing), fp.proved_by(Cert::Effects));
        // A disagreement first, else the first body with no proof.
        let bad = fp.first_unproved();
        if json {
            let why = bad.map_or_else(
                || "null".to_string(),
                |(k, c, u)| {
                    format!(
                        "{{\"body\":{k},\"certificate\":\"{}\",\"kind\":\"{}\",\"reason\":{}}}",
                        c.name(),
                        u.kind(),
                        json_escape(u.reason())
                    )
                },
            );
            let _ = writeln!(
                out,
                "{{\"proof\":{{\"function\":{},\"proved\":{},\"bodies\":{all},\"proved_bodies\":{proved},\"borrowing_bodies\":{borrowing},\"effects_bodies\":{effects},\"unproved\":{why}}}}}",
                json_escape(&fp.name),
                fp.proved()
            );
        } else if let Some((k, c, u)) = bad {
            let what = match u {
                proof::Unproved::Disagreement(_) => {
                    "DISAGREEMENT (a bug of the checker or of the glue)".to_string()
                }
                proof::Unproved::Rejected(_) => {
                    format!("unproved (the checker rejects it with {})", c.errors())
                }
                proof::Unproved::Outside(_) => "unproved".to_string(),
            };
            let _ = writeln!(
                out,
                "proof: `{}`: {what}: {proved} of {all} bodies (borrowing {borrowing}, effects {effects}); body {k}: {}: {}",
                fp.name,
                c.name(),
                u.reason()
            );
        } else {
            let _ = writeln!(out, "proof: `{}`: proved: {all} of {all} bodies", fp.name);
        }
    }
    let (pb, ab) = cov.bodies();
    let (pf, af) = cov.functions();
    let (bb, _) = cov.bodies_by(Cert::Borrowing);
    let (eb, _) = cov.bodies_by(Cert::Effects);
    let dis = cov.disagreements().len();
    let reasons = cov.reasons();
    if json {
        let top: Vec<String> = reasons
            .iter()
            .take(TOP_REASONS)
            .map(|(r, n)| format!("{{\"reason\":{},\"bodies\":{n}}}", json_escape(r)))
            .collect();
        let _ = writeln!(
            out,
            "{{\"proof_coverage\":{{\"proved_bodies\":{pb},\"bodies\":{ab},\"borrowing_bodies\":{bb},\"effects_bodies\":{eb},\"proved_functions\":{pf},\"functions\":{af},\"disagreements\":{dis},\"top_reasons\":[{}]}}}}",
            top.join(",")
        );
    } else {
        let _ = writeln!(
            out,
            "proof coverage: {pb} of {ab} bodies proved ({pf} of {af} functions), {dis} disagreement(s); borrowing {bb} of {ab}, effects {eb} of {ab} bodies"
        );
        for (r, n) in reasons.iter().take(TOP_REASONS) {
            let _ = writeln!(out, "  {n:4} {r}");
        }
    }
    out
}

fn facts(f: &Flags) -> Result<Output> {
    if f.frame {
        return facts_frame(f);
    }
    let path = Path::new(path_arg(f)?);
    let only = f.positional.get(1);
    let (_, c, stderr) = check_flags(f)?;
    let mut text = String::new();
    // A refused program (W0708) has no facts.
    let bodies = if c.refused() {
        &[][..]
    } else {
        &c.analysis.bodies[..]
    };
    for b in bodies {
        if only.is_some_and(|o| *o != b.facts.name) {
            continue;
        }
        text.push_str(&bridge::facts_text(&b.facts));
        if f.model {
            text.push_str(&bridge::model_text(&b.facts).map_err(|e| {
                anyhow::anyhow!("the spec does not run on `{}`: {e}", b.facts.name)
            })?);
        }
    }
    if let (Some(name), true) = (only, text.is_empty()) {
        let names: Vec<&str> = c
            .analysis
            .bodies
            .iter()
            .map(|b| b.facts.name.as_str())
            .collect();
        let bodies = if names.is_empty() {
            "it has no functions or tests".to_string()
        } else {
            format!("the bodies are `{}`", names.join("`, `"))
        };
        return Ok(Output {
            stderr: format!(
                "{stderr}error: no function or test `{name}` in {}; {bodies}\n",
                path.display()
            ),
            code: 1,
            ..Output::default()
        });
    }
    Ok(Output {
        text,
        stderr,
        ..Output::default()
    })
}

/// Prints the core IR of a file or a package, or of one function or test
/// (`docs/ir.md` 3.3). A body that the builder does not lower yet, or that has
/// a type error, gets a comment line. A broken rule of the verifier is a bug
/// of the builder: the command writes it to standard error and exits with 1.
/// Returns true if body `b` of `p` is body `top` or a body inside it: a
/// parent of a parent of `b` is `top`.
fn inside(p: &weft_ir::Program, b: weft_ir::BodyId, top: weft_ir::BodyId) -> bool {
    let mut cur = Some(b);
    // A parent has a lower id, so the walk ends; the bound is for a program
    // that is not well formed.
    for _ in 0..=p.bodies.len() {
        match cur {
            Some(x) if x == top => return true,
            Some(x) => cur = p.body(x).and_then(|d| d.parent),
            None => return false,
        }
    }
    false
}

/// The user `extern fn` items of a program that the IR calls, for `ir --json`.
fn user_externs(
    prog: &weft_sema::Program,
    fns: &std::collections::BTreeMap<weft_sema::FnId, weft_ir::FnId>,
) -> Vec<weft_ir::json::UserExtern> {
    fns.iter()
        .filter_map(|(sf, f)| {
            let d = prog.fns.get(sf.index())?;
            (d.decl.is_extern && !d.is_std).then(|| weft_ir::json::UserExtern {
                f: *f,
                blocking: d.sig.effects.named.contains("Blocking"),
            })
        })
        .collect()
}

/// `facts --frame`: the IR of the facts as JSON (the program that the `ir`
/// pipeline checks, with the copies of the callees at their calls), then the
/// facts and the frame of each component (Track M stage M4).
fn facts_frame(f: &Flags) -> Result<Output> {
    let path = Path::new(path_arg(f)?);
    let mut out = Output::default();
    if f.model || f.positional.get(1).is_some() {
        out.stderr =
            "error: `facts --frame` prints the whole program; give no FUNCTION and no --model\n"
                .into();
        out.code = 1;
        return Ok(out);
    }
    let pkg = load(path)?;
    let options = weft_sema::Options {
        ir_groups: f.groups,
        ..pkg.options(f.profile)
    };
    let analysis = weft_sema::analyze(&pkg.units, options);
    let built = weft_sema::irbuild::build(&analysis);
    let record = weft_sema::factgen::frame::RecordReached::enter();
    let (built, comps) = weft_sema::factgen::components_built(&analysis, built);
    let reached = record.reached();
    drop(record);
    let comps = match comps {
        Ok(c) => c,
        Err(u) => {
            out.stderr = format!("error: the facts do not model the program: {u}\n");
            out.code = 1;
            return Ok(out);
        }
    };
    let rt = weft_ir::json::Runtime {
        no_runtime: options.no_runtime,
        user_externs: user_externs(&analysis.program, &built.fns),
    };
    out.text = weft_ir::json::to_json(&built.program, &built.tys, &rt)
        .map_err(|e| anyhow::anyhow!("cannot write the JSON form of the IR: {e}"))?;
    out.text.push('\n');
    for c in &comps {
        let _ = writeln!(out.text, "// entry b{}", c.entry.index());
        out.text.push_str(&bridge::facts_text(&c.facts));
        out.text
            .push_str(&weft_sema::factgen::frame::frame_text(c, &reached));
    }
    Ok(out)
}

fn ir(f: &Flags) -> Result<Output> {
    let path = Path::new(path_arg(f)?);
    let only = f.positional.get(1);
    let pkg = load(path)?;
    let options = pkg.options(f.profile);
    let no_runtime = options.no_runtime;
    let analysis = weft_sema::analyze(&pkg.units, options);
    let built = weft_sema::irbuild::build(&analysis);
    let at = |unit: usize, span: weft_syntax::ast::Span| {
        pkg.files.get(unit).map_or_else(
            || format!("{}..{}", span.lo, span.hi),
            |sf| {
                let (line, col) = sf.line_col(span.lo);
                format!("{}:{line}:{col}", sf.name_at(span.lo))
            },
        )
    };
    let mut out = Output::default();
    if f.json {
        // The JSON form is of the whole program (Track M reads it).
        if only.is_some() {
            out.stderr = "error: `ir --json` prints the whole program; give no FUNCTION\n".into();
            out.code = 1;
            return Ok(out);
        }
        let rt = weft_ir::json::Runtime {
            no_runtime,
            user_externs: user_externs(&analysis.program, &built.fns),
        };
        out.text = weft_ir::json::to_json(&built.program, &built.tys, &rt)
            .map_err(|e| anyhow::anyhow!("cannot write the JSON form of the IR: {e}"))?;
        out.text.push('\n');
    }
    match only {
        _ if f.json => {}
        None => out.text = weft_sema::irbuild::text(&built, &at),
        Some(name) => {
            let Some(e) = built.entries.iter().find(|e| e.name == *name) else {
                let names: Vec<&str> = built.entries.iter().map(|e| e.name.as_str()).collect();
                let bodies = if names.is_empty() {
                    "it has no functions or tests".to_string()
                } else {
                    format!("the bodies are `{}`", names.join("`, `"))
                };
                out.stderr = format!(
                    "error: no function or test `{name}` in {}; {bodies}\n",
                    path.display()
                );
                out.code = 1;
                return Ok(out);
            };
            match &e.outcome {
                weft_sema::irbuild::Outcome::Built(id) => {
                    // The body, then the bodies inside it (its closures).
                    for b in 0..built.program.bodies.len() {
                        let b = weft_ir::BodyId(u32::try_from(b).unwrap_or(u32::MAX));
                        if inside(&built.program, b, *id) {
                            if !out.text.is_empty() {
                                out.text.push('\n');
                            }
                            out.text += &weft_ir::print::print_body(&built.program, &built.tys, b);
                        }
                    }
                }
                weft_sema::irbuild::Outcome::Unsupported(u) => {
                    out.stderr = format!(
                        "error: `{name}` has no IR: the builder does not lower {} at {} (stage {})\n",
                        u.construct.name(),
                        at(e.unit, u.span),
                        u.construct.stage()
                    );
                    out.code = 1;
                }
                weft_sema::irbuild::Outcome::NoIr(n) => {
                    out.stderr = format!("error: `{name}` has no IR: {}\n", n.reason());
                    out.code = 1;
                }
            }
        }
    }
    for b in &built.broken {
        let _ = writeln!(out.stderr, "error: a bug of the IR builder: {b}");
        out.code = 1;
    }
    Ok(out)
}

fn agree(f: &Flags) -> Result<Output> {
    let (_, c, stderr) = check_flags(f)?;
    let mut out = agree_text(&c, "");
    out.stderr = stderr;
    Ok(out)
}

/// The output of `agree` for one check. `what` follows the count of bodies.
fn agree_text(c: &Checked, what: &str) -> Output {
    match agreement(c) {
        Ok(n) => Output {
            text: format!("agree: the checker and spec/weft.dl agree on {n} bodies{what}\n"),
            ..Output::default()
        },
        Err(bad) => {
            let mut text = String::new();
            for b in bad {
                let _ = match &b.spec {
                    Ok(spec) if *spec != b.checker => writeln!(
                        text,
                        "disagree in `{}`\n  checker: {:?}\n  spec:    {spec:?}",
                        b.function, b.checker
                    ),
                    Ok(_) => writeln!(text, "disagree in `{}`: the evidence", b.function),
                    Err(e) => writeln!(text, "disagree in `{}`: {e}", b.function),
                };
                for e in &b.evidence {
                    let _ = writeln!(text, "  evidence: {e}");
                }
            }
            if !what.is_empty() {
                let _ = writeln!(text, "(the bodies{what})");
            }
            Output {
                text,
                code: 1,
                ..Output::default()
            }
        }
    }
}

/// Runs user lint rules. A rule file defines `lint(Name, Node)`.
fn lint(f: &Flags) -> Result<Output> {
    let rules_path = f.rules.as_ref().context("lint needs --rules RULES.dl")?;
    let src =
        std::fs::read_to_string(rules_path).with_context(|| format!("cannot read {rules_path}"))?;
    let user = parse_program_named(rules_path, &src).map_err(|e| anyhow::anyhow!("{e}"))?;
    if !user.relations_defined().contains("lint") {
        bail!("{rules_path} must define `lint(Name, Node)`");
    }
    let heads = user
        .rules()
        .iter()
        .map(|r| (r.head.relation.as_str(), r.head.terms.len(), &r.loc));
    let facts = user
        .facts()
        .iter()
        .map(|f| (f.relation.as_str(), f.values.len(), &f.loc));
    if let Some((_, n, loc)) = heads
        .chain(facts)
        .find(|&(rel, n, _)| rel == "lint" && n != 2)
    {
        bail!("{loc}: `lint` must have 2 arguments (Name, Node), found {n}");
    }
    let mut program = bridge::spec().clone();
    program.extend(user);
    let (pkg, c, stderr) = check_flags(f)?;
    let mut text = String::new();
    let mut count = 0;
    for b in &c.analysis.bodies {
        let out = evaluate(
            &program,
            bridge::database(&b.facts),
            EvalOptions { provenance: false },
        )
        .map_err(|e| anyhow::anyhow!("{e}"))?;
        for t in out.tuples("lint") {
            let [name, node] = t.as_slice() else {
                continue;
            };
            let name = out.display_value(*name).trim_matches('"').to_string();
            let node = out.display_value(*node);
            let span = node
                .strip_prefix('n')
                .and_then(|n| n.parse::<usize>().ok())
                .and_then(|n| b.facts.nodes.get(n))
                .map(|n| n.span)
                .unwrap_or_default();
            let mut d = Diagnostic::warning(
                Code::L0001,
                format!("lint `{name}` in `{}`", b.facts.name),
                span,
            );
            d.unit = b.unit;
            text.push_str(&render(&pkg, &d));
            count += 1;
        }
    }
    let _ = writeln!(text, "{count} lint warning(s)");
    Ok(Output {
        text,
        stderr,
        ..Output::default()
    })
}

fn explain(f: &Flags) -> Result<Output> {
    let code = path_arg(f)?;
    let c = codes::lookup(code).with_context(|| format!("unknown code `{code}`"))?;
    Ok(Output {
        text: format!("{}: {}\nrule: {}\n{}\n", c.code, c.title, c.rule, c.text),
        ..Output::default()
    })
}

fn deps(f: &Flags) -> Result<Output> {
    let path = Path::new(path_arg(f)?);
    let (pkg, c) = check_path(path, Profile::default())?;
    let mut text = String::new();
    let mut bad = 0;
    for d in package_diags(&pkg, &c.analysis) {
        text.push_str(&render(&pkg, &d));
        bad += 1;
    }
    for dep in &pkg.deps {
        let _ = writeln!(
            text,
            "dependency `{}`: authority [{}]",
            dep.name,
            dep.written.join(", ")
        );
    }
    let _ = writeln!(text, "{bad} authority error(s)");
    Ok(Output {
        text,
        code: u8::from(bad > 0),
        ..Output::default()
    })
}

/// Where `run` and `test` write. A live sink writes to the process at once.
struct Sink {
    live: bool,
    out: Output,
}

impl Sink {
    fn stdout(&mut self, s: &str) {
        if self.live {
            print!("{s}");
        } else {
            self.out.text.push_str(s);
        }
    }

    fn stderr(&mut self, s: &str) {
        if self.live {
            eprint!("{s}");
        } else {
            self.out.stderr.push_str(s);
        }
    }
}

/// Checks the program for `run` and `test`. Writes the diagnostics to standard
/// error. Returns `None` if the program has errors and `--unchecked` is not given.
fn checked_program(f: &Flags, sink: &mut Sink) -> Result<Option<(Package, Checked)>> {
    let path = Path::new(path_arg(f)?);
    let (pkg, c, note) = check_flags(f)?;
    sink.stderr(&note);
    for d in &c.diags {
        sink.stderr(&render(&pkg, d));
    }
    if c.ok() || f.unchecked {
        return Ok(Some((pkg, c)));
    }
    let errors = c
        .diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    sink.stderr(&format!(
        "error: {} has {errors} error(s); it does not run. Fix them, or give --unchecked to run it anyway\n",
        path.display()
    ));
    sink.out.code = 1;
    Ok(None)
}

fn run_options(f: &Flags, pkg: &Package, capture: bool) -> RunOptions {
    let defaults = RunOptions::default();
    RunOptions {
        seed: f.seed.unwrap_or(defaults.seed),
        workers: f.workers.unwrap_or(defaults.workers),
        quantum: f.quantum.unwrap_or(defaults.quantum),
        capture_output: capture,
        no_runtime: pkg.options(f.profile).no_runtime,
        oracle: f.oracle,
        fact_oracle: f.fact_oracle,
        ir_trace: f.ir_trace,
        ..defaults
    }
}

/// The lines of `--ir-trace` and the note of `--fact-oracle` for a run.
fn trace_notes(o: &weft_interp::RunOutcome) -> String {
    let mut s = String::new();
    for t in &o.ir_trace {
        let _ = writeln!(
            s,
            "ir-trace: frame {} b{} bb{} {}",
            t.frame, t.body, t.block, t.stmt
        );
    }
    if let Some(r) = &o.fact_oracle {
        match &r.skipped {
            Some(why) => {
                let _ = writeln!(s, "note: --fact-oracle: the oracle checks nothing: {why}");
            }
            None => {
                let _ = writeln!(
                    s,
                    "note: --fact-oracle: {} frame(s), {} step(s), {} check(s), {} place(s) with no name, {} summary check(s), {} summary access(es) not checked, {} frame op(s) not checked, {} abort check(s) not made, {} task check(s), {} task access(es) not checked, {} with check(s), {} resume event(s) of a clause frame, {} at another node, {} copied frame(s) of A5, {} handler mismatch(es) of A5, {} copied wait(s) of A4, {} fault check(s) of C6, {} fault(s) not checked, {} fault(s) of a rejected program",
                    r.frames, r.steps, r.checks, r.unnamed, r.summary, r.summary_unnamed, r.summary_skipped, r.abort_skipped, r.task, r.task_unnamed, r.with, r.site_flips, r.site_flips_other, r.clause_copied, r.clause_handler_mismatch, r.copy_waits, r.faults, r.fault_skipped, r.fault_rejected
                );
            }
        }
    }
    s
}

/// Shows a run-time error, with its location when the program is one file.
fn runtime_error(pkg: &Package, e: &RuntimeError) -> String {
    let mut s = format!("error: {e}\n");
    if let (Some(span), [_, file]) = (e.span, pkg.files.as_slice()) {
        let (line, col) = file.line_col(span.lo);
        let _ = writeln!(s, "  --> {}:{line}:{col}", file.name_at(span.lo));
    }
    s
}

/// `weft run`: checks the program, then runs `fn main`.
fn run_main(f: &Flags, live: bool) -> Result<Output> {
    let mut sink = Sink {
        live,
        out: Output::default(),
    };
    let Some((pkg, c)) = checked_program(f, &mut sink)? else {
        return Ok(sink.out);
    };
    let opts = run_options(f, &pkg, !live);
    let (outcome, err) = match weft_interp::run_main(&c, &opts) {
        Ok(o) => (o, None),
        Err(e) => (*e.outcome.clone(), Some(e)),
    };
    sink.stderr(&trace_notes(&outcome));
    if !live {
        sink.stdout(&outcome.stdout);
        sink.stderr(&outcome.stderr);
    }
    if let Some(e) = err {
        sink.stderr(&runtime_error(&pkg, &e));
        sink.out.code = 1;
    }
    Ok(sink.out)
}

/// `weft test`: checks the program, then runs each test block. Each test
/// writes its output, then one result line.
fn run_tests(f: &Flags, live: bool) -> Result<Output> {
    let mut sink = Sink {
        live,
        out: Output::default(),
    };
    let Some((pkg, c)) = checked_program(f, &mut sink)? else {
        return Ok(sink.out);
    };
    let opts = run_options(f, &pkg, true);
    let (mut passed, mut failed) = (0, 0);
    let path = path_arg(f)?;
    let results = match weft_interp::run_tests(&c, &opts) {
        Ok(results) => results,
        Err(e) => {
            sink.stderr(&runtime_error(&pkg, &e));
            sink.out.code = 1;
            return Ok(sink.out);
        }
    };
    if results.is_empty() {
        sink.stderr(&format!("note: {path} has no test blocks\n"));
    }
    for t in results {
        sink.stdout(&t.outcome.stdout);
        sink.stderr(&t.outcome.stderr);
        sink.stderr(&trace_notes(&t.outcome));
        match &t.message {
            None => {
                passed += 1;
                sink.stdout(&format!("test {}: ok\n", t.name));
            }
            Some(m) => {
                failed += 1;
                sink.stdout(&format!("test {}: FAILED: {m}\n", t.name));
            }
        }
    }
    sink.stdout(&format!("{path}: {passed} passed, {failed} failed\n"));
    sink.out.code = u8::from(failed > 0);
    Ok(sink.out)
}
