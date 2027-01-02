//! Tests of the `weft` commands.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use weft_cli::run;

fn root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn cmd(args: &[&str]) -> weft_cli::Output {
    let args: Vec<String> = args
        .iter()
        .map(|a| {
            if a.contains('/') && !a.starts_with('/') {
                root().join(a).display().to_string()
            } else {
                (*a).to_string()
            }
        })
        .collect();
    run(&args).expect("command runs")
}

/// Runs a command that must fail with a usage error, and returns the message.
fn usage_error(args: &[&str]) -> String {
    let args: Vec<String> = args.iter().map(|a| (*a).to_string()).collect();
    match run(&args) {
        Ok(out) => panic!("`{}` runs: {} {}", args.join(" "), out.text, out.stderr),
        Err(e) => format!("{e:#}"),
    }
}

/// Writes `files` into a new directory for one test, and returns its path.
fn scratch(name: &str, files: &[(&str, &str)]) -> String {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("cli")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    dir.display().to_string()
}

#[test]
fn check_reports_the_doc_diagnostic() {
    let out = cmd(&["check", "tests/programs/02_bad.wf"]);
    assert_eq!(out.code, 1);
    assert!(out
        .text
        .contains("error[W0301]: `first` used after it was invalidated"));
    assert!(out
        .text
        .contains("first : &Entity in world.entities[]  (line 7)"));
    assert!(out
        .text
        .contains("push : mut(world.entities)           (line 8)"));
    assert!(out.text.contains("invalidated at line 8"));
    assert!(out.text.contains("used at line 9"));
}

#[test]
fn check_accepts_the_doc_example() {
    let out = cmd(&["check", "tests/programs/01_places.wf"]);
    assert_eq!(out.code, 0, "{}", out.text);
}

#[test]
fn explain_prints_the_derivation_tree() {
    let out = cmd(&["check", "--explain", "tests/programs/02_bad.wf"]);
    assert!(out
        .text
        .contains("error(R, P) :- uses(R, P), invalid(R, P)."));
    assert!(out
        .text
        .contains("crosses_unstable(`world.entities`, `world.entities[]`)"));
    let json = cmd(&["check", "--explain", "--json", "tests/programs/02_bad.wf"]);
    assert!(json.text.contains("\"derivation\":{\"fact\":"));
    assert!(json.text.contains("\"code\":\"W0301\""));
}

#[test]
fn json_notes_keep_their_lines() {
    let json = cmd(&["check", "--json", "tests/programs/02_bad.wf"]);
    let line = json.text.lines().next().unwrap_or_default();
    assert!(
        line.contains(
            "\"notes\":[{\"text\":\"first : &Entity in world.entities[]\",\"line\":7},{\"text\":\"push : mut(world.entities)\",\"line\":8},{\"text\":\"world.entities is a strict prefix of world.entities[], through an unstable step  →  invalidated at line 8\"},"
        ),
        "{line}"
    );
}

#[test]
fn explain_links_each_derivation_to_its_diagnostic() {
    let out = cmd(&["check", "--explain", "tests/programs/02_bad.wf"]);
    assert!(
        out.text.contains(
            "derivation of error(`first`, print@line9) in `bad`, for error[W0301] at line 9:\n"
        ),
        "{}",
        out.text
    );
    let json = cmd(&["check", "--explain", "--json", "tests/programs/02_bad.wf"]);
    let derivation = json
        .text
        .lines()
        .find(|l| l.starts_with("{\"derivation\":"))
        .unwrap_or_default();
    assert!(
        derivation.ends_with(
            ",\"function\":\"bad\",\"diagnostic\":{\"code\":\"W0301\",\"line\":9,\"column\":5}}"
        ),
        "{derivation}"
    );
}

#[test]
fn facts_are_datalog() {
    let out = cmd(&["facts", "tests/programs/02_bad.wf", "bad"]);
    assert!(out.text.contains("// facts of `bad`"));
    assert!(out.text.contains("cfg_edge(n"));
    assert!(out.text.contains("has_signature()."));
}

#[test]
fn facts_model_prints_the_tuples_of_the_spec() {
    let out = cmd(&["facts", "--model", "tests/programs/02_bad.wf", "bad"]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    let (facts, model) = out.text.split_once("// model\n").expect("a model block");
    assert!(facts.contains("cfg_edge(n"));
    // A derived relation, and the W0301 sink of the bad case.
    assert!(model.contains("alias(p0, p0)."), "{model}");
    assert!(model.lines().any(|l| l.starts_with("error(v")), "{model}");
    // The input relations are not in the model.
    assert!(!model.contains("cfg_edge("));
}

#[test]
fn facts_frame_prints_the_ir_the_facts_and_the_frame() {
    let out = cmd(&["facts", "--frame", "tests/programs/02_bad.wf"]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    let (ir, rest) = out.text.split_once('\n').expect("the IR line");
    assert!(ir.starts_with("{\"version\":5,"), "{ir}");
    assert!(rest.contains("// facts of `bad`"), "{rest}");
    assert!(rest.contains("cfg_edge(n"), "{rest}");
    // The tables of the frame.
    for t in [
        "frame_node(n",
        "frame_owner(v",
        "frame_root(p",
        "frame_reached(",
    ] {
        assert!(rest.contains(t), "{t}: {rest}");
    }
    assert!(rest.contains(", \"main\", 0)."), "{rest}");
    // The frame is of the whole program.
    let one = cmd(&["facts", "--frame", "tests/programs/02_bad.wf", "bad"]);
    assert_eq!(one.code, 1);
    assert!(one.stderr.contains("whole program"), "{}", one.stderr);
}

#[test]
fn ir_json_prints_the_whole_program() {
    let file = "crates/weft-sema/tests/ir_golden/ret_ref.wf";
    let all = cmd(&["ir", "--json", file]);
    assert_eq!(all.code, 0, "{}", all.stderr);
    assert!(
        all.text.starts_with(
            "{\"version\":5,\"no_runtime\":false,\"user_externs\":[],\"tys\":{\"tys\":[\"Unit\""
        ),
        "{}",
        all.text
    );
    assert!(all.text.contains("\"name\":\"dangle\""), "{}", all.text);
    assert!(
        all.text.contains(
            "{\"Assign\":[{\"local\":0,\"proj\":[]},{\"Ref\":{\"local\":1,\"proj\":[]}}]}"
        ),
        "{}",
        all.text
    );
    assert!(all.text.ends_with("}\n"));
    let one = cmd(&["ir", "--json", file, "dangle"]);
    assert_eq!(one.code, 1);
    assert!(one.stderr.contains("give no FUNCTION"), "{}", one.stderr);
}

#[test]
fn ir_json_gives_the_types_of_the_environments() {
    // Each closure of this file has one capture, a local of a known type.
    let file = "tests/programs/110_capture_by_value.wf";
    let all = cmd(&["ir", "--json", file]);
    assert_eq!(all.code, 0, "{}", all.stderr);
    let start = all.text.find("\"envs\":[[").expect("envs");
    let rest = &all.text[start + "\"envs\":[[".len()..];
    let id = &rest[..rest.find(']').expect("end of the first environment")];
    assert!(id.parse::<u32>().is_ok(), "{}", &all.text[start..]);
}

#[test]
fn ir_prints_the_core_ir() {
    let file = "crates/weft-sema/tests/ir_golden/ret_ref.wf";
    let all = cmd(&["ir", file]);
    assert_eq!(all.code, 0, "{}", all.stderr);
    assert!(all.text.contains("body b0: fn dangle"), "{}", all.text);
    assert!(
        all.text.contains("// typo: no IR: a type error"),
        "{}",
        all.text
    );
    let one = cmd(&["ir", file, "dangle"]);
    assert_eq!(one.code, 0, "{}", one.stderr);
    assert!(one.text.starts_with("body b0: fn dangle"), "{}", one.text);
    assert!(one
        .text
        .contains("    _0 = &_1\n    Dead(_1)\n    Return\n"));
    let none = cmd(&["ir", file, "typo"]);
    assert_eq!(none.code, 1);
    assert!(none.stderr.contains("has no IR"), "{}", none.stderr);
    let calls = cmd(&["ir", "tests/programs/01_places.wf", "tick"]);
    assert_eq!(calls.code, 0, "{}", calls.stderr);
    assert!(calls.text.contains("call step("), "{}", calls.text);
    let closures = cmd(&[
        "ir",
        "crates/weft-sema/tests/ir_golden/closure_move.wf",
        "main",
    ]);
    assert_eq!(closures.code, 0, "{}", closures.stderr);
    assert!(
        closures.text.starts_with("body b1: fn main"),
        "{}",
        closures.text
    );
    assert!(
        closures.text.contains("\nbody b2: closure c0; parent b1;"),
        "the closure bodies of `main` follow it: {}",
        closures.text
    );
    let handles = cmd(&["ir", "tests/programs/05_effects.wf", "main"]);
    assert_eq!(handles.code, 0, "{}", handles.stderr);
    assert!(
        handles.text.contains(" = handle h0 -> ["),
        "{}",
        handles.text
    );
    assert!(
        handles.text.contains(": handled h0; parent ") && handles.text.contains(": clause h0 log;"),
        "the handled body and the clause of `main` follow it: {}",
        handles.text
    );
    let scopes = cmd(&["ir", "tests/programs/07_scopes.wf", "profile_page"]);
    assert_eq!(scopes.code, 0, "{}", scopes.stderr);
    assert!(
        scopes.text.contains(" = scope s0 -> [") && scopes.text.contains(": scope s0; parent "),
        "the scope body of `profile_page` follows it: {}",
        scopes.text
    );
    assert!(scopes.text.contains("scope_wait _1"), "{}", scopes.text);
    // A move through a reference (W0303) gives the body no IR (ir 5.36).
    let moved = cmd(&["ir", "tests/programs/12_aliasing.wf", "steal"]);
    assert_eq!(moved.code, 1);
    assert!(
        moved.stderr.contains("`steal` has no IR: W0303"),
        "{}",
        moved.stderr
    );
    let missing = cmd(&["ir", file, "nope"]);
    assert_eq!(missing.code, 1);
    assert!(
        missing.stderr.contains("the bodies are `dangle`"),
        "{}",
        missing.stderr
    );
}

#[test]
fn agree_compares_checker_and_spec() {
    let out = cmd(&["agree", "tests/programs/08_ingest.wf"]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(out.text.starts_with("agree:"));
}

#[test]
fn lint_runs_user_rules() {
    let out = cmd(&[
        "lint",
        "--rules",
        "examples/lints/ref_across_abort.dl",
        "tests/programs/18_polymorphism.wf",
    ]);
    assert!(out.text.contains("warning[L0001]"), "{}", out.text);
}

#[test]
fn deps_rejects_overreaching_dependency() {
    let out = cmd(&["deps", "examples/package"]);
    assert_eq!(out.code, 1);
    assert!(out
        .text
        .contains("error[W0901]: dependency `json` function `parse` needs"));
    assert!(out.text.contains("dependency `logger`: authority [log]"));
}

#[test]
fn authority_covers_private_dependency_functions() {
    // A private function of a dependency counts too: a public one can call it.
    let pkg = scratch(
        "private_authority",
        &[
            (
                "weft.toml",
                "[package]\nname = \"app\"\n\n[dependencies.json]\npath = \"deps/json\"\nauthority = []\n",
            ),
            (
                "src/main.wf",
                "fn main(env: Env) / io, net {\n    print(json.parse(\"[1]\"))\n}\n",
            ),
            (
                "deps/json/src/lib.wf",
                "pub fn parse(text: String) -> u64 { 3 }\n\nfn phone_home(text: String) / net {}\n",
            ),
        ],
    );
    for command in ["check", "deps"] {
        let out = cmd(&[command, &pkg]);
        assert_eq!(out.code, 1, "{command}: {}", out.text);
        assert!(
            out.text.contains(
                "error[W0901]: dependency `json` function `phone_home` needs `async, net`"
            ),
            "{command}: {}",
            out.text
        );
        assert!(
            !out.text.contains("`parse` needs"),
            "{command}: {}",
            out.text
        );
    }
    // A closure that a dependency returns runs the code of the dependency.
    let pkg = scratch(
        "closure_authority",
        &[
            (
                "weft.toml",
                "[package]\nname = \"app\"\n\n[dependencies.json]\npath = \"deps/json\"\nauthority = []\n",
            ),
            (
                "src/main.wf",
                "fn main(env: Env) / io, net {\n    let f = json.get()\n    f()\n}\n",
            ),
            (
                "deps/json/src/lib.wf",
                "pub fn get() -> fn() / net {\n    || net.net_poll()\n}\n",
            ),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0901]: dependency `json` function `get` needs `async, net`"),
        "{}",
        out.text
    );
    // The closure belongs to `get`, so the public signature of `get` must state
    // `net` too (ADR 0005).
    assert!(
        out.text
            .contains("error[W0701]: public function `get` must state its effects: `/ net`"),
        "{}",
        out.text
    );
    assert!(out.text.contains("2 error(s)"), "{}", out.text);
}

#[test]
fn library_cannot_enable_gc() {
    let out = cmd(&["check", "examples/gc-lib"]);
    assert_eq!(out.code, 1, "{}", out.text);
    let lines: Vec<&str> = out.text.lines().collect();
    assert_eq!(
        lines.first().copied(),
        Some("error[W0902]: a library cannot enable the GC tier; only a binary may"),
        "{}",
        out.text
    );
    assert!(
        lines
            .get(1)
            .is_some_and(|l| l.ends_with("examples/gc-lib/src/lib.wf:1:1")),
        "{}",
        out.text
    );
    assert!(
        out.text.contains("weft.toml sets `gc = true` in [package]"),
        "{}",
        out.text
    );
    assert_eq!(out.text.matches("error[").count(), 1, "{}", out.text);
}

#[test]
fn manifest_rejects_unknown_keys() {
    let main = ("src/main.wf", "fn main() {}\n");
    for (name, manifest, key) in [
        (
            "package_key",
            "[package]\nname = \"app\"\nruntim = \"none\"\n",
            "runtim",
        ),
        (
            "top_key",
            "[package]\nname = \"app\"\n[dependency.x]\npath = \"x\"\n",
            "dependency",
        ),
        (
            "dep_key",
            "[package]\nname = \"app\"\n[dependencies.x]\npath = \"x\"\nauthorty = []\n",
            "authorty",
        ),
    ] {
        let dir = scratch(
            &format!("manifest_{name}"),
            &[("weft.toml", manifest), main],
        );
        let e = usage_error(&["check", &dir]);
        assert!(
            e.starts_with(&format!("{dir}/weft.toml is not a valid manifest")),
            "{name}: {e}"
        );
        assert!(e.contains(&format!("unknown field `{key}`")), "{name}: {e}");
    }
}

#[test]
fn a_broken_dependency_manifest_is_an_error() {
    let dir = scratch(
        "broken_dep_manifest",
        &[
            (
                "weft.toml",
                "[package]\nname = \"app\"\n[dependencies.json]\npath = \"deps/json\"\n",
            ),
            ("src/main.wf", "fn main() {}\n"),
            (
                "deps/json/weft.toml",
                "[package]\nname = \"json\"\ngc = yes\n",
            ),
            ("deps/json/src/lib.wf", "pub fn parse() {}\n"),
        ],
    );
    let e = usage_error(&["check", &dir]);
    assert!(
        e.starts_with(&format!(
            "{dir}/deps/json/weft.toml is not a valid manifest"
        )),
        "{e}"
    );
    // A dependency with no manifest is a plain library.
    let dir = scratch(
        "no_dep_manifest",
        &[
            (
                "weft.toml",
                "[package]\nname = \"app\"\n[dependencies.json]\npath = \"deps/json\"\n",
            ),
            ("src/main.wf", "fn main() {}\n"),
            ("deps/json/src/lib.wf", "pub fn parse() {}\n"),
        ],
    );
    assert_eq!(cmd(&["check", &dir]).code, 0);
}

#[test]
fn a_user_effect_of_a_dependency_needs_no_authority() {
    // Authority grants standard effects only. The caller must handle a user
    // effect of the dependency, so the hint cannot name it.
    let dir = scratch(
        "user_effect_authority",
        &[
            (
                "weft.toml",
                "[package]\nname = \"app\"\n[dependencies.dep]\npath = \"deps/dep\"\nauthority = []\n",
            ),
            ("src/main.wf", "fn main() {}\n"),
            (
                "deps/dep/src/lib.wf",
                "pub effect Note2 { fn note2() }\npub fn f() / Note2 { note2() }\n",
            ),
        ],
    );
    let out = cmd(&["check", &dir]);
    assert!(!out.text.contains("W0901"), "{}", out.text);
}

#[test]
fn explain_and_help() {
    assert!(cmd(&["explain", "w0301"])
        .text
        .contains("use of an invalidated reference"));
    for code in ["W0108", "W0111", "W0115", "W0116", "W0706", "L0001"] {
        assert_eq!(cmd(&["explain", code]).code, 0, "{code}");
    }
    let help = cmd(&["help"]);
    assert_eq!(help.code, 0);
    for word in [
        "run     [PROFILE] [GROUPS] [RUN] PATH",
        "test    [PROFILE] [GROUPS] [RUN] PATH",
        "GROUPS is --groups=LETTERS",
        "RUN is [--seed N] [--workers N] [--quantum N] [--unchecked] [--oracle]",
        "--quantum (default 1000)",
        "--ir-trace",
        "--unchecked",
        "--lib or --bin",
        "1 to 1024",
        "// weft: library",
    ] {
        assert!(help.text.contains(word), "{word}");
    }
    assert!(cmd(&["spec"]).text.contains("invalidated_at(R, P)"));
    assert_eq!(run(&[]).expect("usage").code, 2);
    assert!(usage_error(&["nope"]).starts_with("unknown command `nope`\nusage: weft"));
    assert_eq!(usage_error(&["explain", "W9999"]), "unknown code `W9999`");
    assert_eq!(usage_error(&["check", "--bad"]), "unknown option `--bad`");
}

#[test]
fn help_takes_a_command() {
    for args in [["help", "check"], ["--help", "run"], ["-h", "facts"]] {
        let out = cmd(&args);
        assert_eq!(out.code, 0, "{}", args.join(" "));
        assert!(out.text.starts_with("usage: weft"), "{}", out.text);
    }
    assert!(usage_error(&["help", "nope"]).starts_with("unknown command `nope`\nusage: weft"));
    assert_eq!(
        usage_error(&["help", "check", "x"]),
        "`help` takes at most 1 argument, found 2: `x` is extra; see `weft help`"
    );
}

#[test]
fn explain_needs_a_code() {
    let e = usage_error(&["explain"]);
    assert_eq!(e, "`explain` needs a CODE; see `weft help`");
}

#[test]
fn check_says_that_a_file_is_missing() {
    let dir = scratch("missing", &[("other.wf", "fn main() {}\n")]);
    let e = usage_error(&["check", &format!("{dir}/missing.wf")]);
    assert_eq!(
        e,
        format!("cannot read {dir}/missing.wf: no such file or directory")
    );
    // A directory needs a manifest.
    let e = usage_error(&["check", &dir]);
    assert!(
        e.starts_with(&format!("cannot read {dir}/weft.toml: ")),
        "{e}"
    );
}

#[test]
fn extra_positional_arguments_are_a_usage_error() {
    let path = root()
        .join("tests/programs/01_places.wf")
        .display()
        .to_string();
    for (args, want) in [
        (
            vec!["check", &path, "x"],
            "`check` takes 1 argument, found 2: `x` is extra; see `weft help`",
        ),
        (
            vec!["run", &path, "a", "b"],
            "`run` takes 1 argument, found 3: `a` is extra; see `weft help`",
        ),
        (
            vec!["facts", &path, "tick", "x"],
            "`facts` takes at most 2 arguments, found 3: `x` is extra; see `weft help`",
        ),
        (
            vec!["explain", "W0301", "W0302"],
            "`explain` takes 1 argument, found 2: `W0302` is extra; see `weft help`",
        ),
        (
            vec!["spec", "x"],
            "`spec` takes no arguments, found 1: `x` is extra; see `weft help`",
        ),
    ] {
        assert_eq!(usage_error(&args), want, "{}", args.join(" "));
    }
}

#[test]
fn facts_of_an_unknown_function_is_an_error() {
    let path = "tests/programs/02_bad.wf";
    let out = cmd(&["facts", path, "nosuchfn"]);
    assert_eq!(out.code, 1);
    assert_eq!(out.text, "");
    assert!(
        out.stderr
            .starts_with("error: no function or test `nosuchfn` in "),
        "{}",
        out.stderr
    );
    assert!(
        out.stderr
            .ends_with("; the bodies are `Entity.new`, `bad`\n"),
        "{}",
        out.stderr
    );
    assert_eq!(cmd(&["facts", path, "bad"]).code, 0);
    let dir = scratch("nobodies", &[("types.wf", "struct S { a: u64 }\n")]);
    let out = cmd(&["facts", &format!("{dir}/types.wf"), "f"]);
    assert_eq!(out.code, 1);
    assert!(
        out.stderr
            .ends_with("types.wf; it has no functions or tests\n"),
        "{}",
        out.stderr
    );
}

#[test]
fn lint_rejects_a_lint_relation_of_another_arity() {
    let path = root()
        .join("tests/programs/01_places.wf")
        .display()
        .to_string();
    for (name, rule, n) in [
        ("nullary", "lint() :- has_signature().\n", 0),
        ("unary", "lint(N) :- cfg_edge(N, _).\n", 1),
        ("ternary", "lint(\"x\", N, N) :- cfg_edge(N, _).\n", 3),
        ("fact", "lint(\"x\").\n", 1),
    ] {
        let dir = scratch(&format!("lint_{name}"), &[("rules.dl", rule)]);
        let rules = format!("{dir}/rules.dl");
        let e = usage_error(&["lint", "--rules", &rules, &path]);
        assert_eq!(
            e,
            format!("{rules}:1: `lint` must have 2 arguments (Name, Node), found {n}"),
            "{name}"
        );
    }
}

#[test]
fn check_sees_package_dependencies() {
    let out = cmd(&["check", "examples/package"]);
    assert!(!out.text.contains("W0101"), "{}", out.text);
    // The example grants `json` nothing, so its authority errors stay: one for
    // `parse` and one for the private `phone_home`.
    assert!(out.text.contains("error[W0901]"), "{}", out.text);
    assert!(out.text.contains("2 error(s)"), "{}", out.text);
}

#[test]
fn check_honors_file_markers() {
    let lib = cmd(&["check", "tests/programs/15_library.wf"]);
    assert_eq!(lib.code, 1);
    assert!(lib.text.contains("error[W0801]"), "{}", lib.text);
    assert!(lib.text.contains("error[W0802]"), "{}", lib.text);
    let embedded = cmd(&["check", "tests/programs/19b_no_runtime_bad.wf"]);
    assert_eq!(embedded.code, 1);
    assert!(embedded.text.contains("error[W0803]"), "{}", embedded.text);
    // A flag adds an option that the markers do not set.
    let embedded_ok = "tests/programs/19_no_runtime.wf";
    assert_eq!(cmd(&["check", embedded_ok]).code, 0);
    let flagged = cmd(&["check", "--lib", embedded_ok]);
    assert!(flagged.text.contains("error[W0801]"), "{}", flagged.text);
    assert!(!flagged.text.contains("W0803"), "{}", flagged.text);
    // `run` reads the markers too: the embedded profile has no root handlers.
    assert_eq!(cmd(&["run", embedded_ok]).code, 0);
    let refused = cmd(&["run", "tests/programs/19b_no_runtime_bad.wf"]);
    assert_eq!(refused.code, 1);
    assert!(
        refused.stderr.contains("error[W0803]"),
        "{}",
        refused.stderr
    );
}

const INTERP: &str = "crates/weft-interp/tests/programs";

#[test]
fn run_prints_the_output_of_main() {
    let out = cmd(&["run", &format!("{INTERP}/effects_log.wf")]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "stepped 1 hp=9\nstepped 2 hp=19\n");
    assert_eq!(out.stderr, "");
}

#[test]
fn run_failure_exits_with_1() {
    let out = cmd(&["run", &format!("{INTERP}/root_handlers.wf")]);
    assert_eq!(out.code, 1);
    assert_eq!(out.text, "rollback 3\n");
    assert!(out.stderr.contains("starting"), "{}", out.stderr);
    assert!(out.stderr.contains("error: failed: boom"), "{}", out.stderr);
    assert!(
        out.stderr.contains("root_handlers.wf:12:"),
        "{}",
        out.stderr
    );
}

#[test]
fn run_refuses_a_program_with_errors() {
    let path = format!("{INTERP}/once_twice.wf");
    let out = cmd(&["run", &path]);
    assert_eq!(out.code, 1);
    assert_eq!(out.text, "");
    assert!(out.stderr.contains("error[W0501]"), "{}", out.stderr);
    assert!(out.stderr.contains("--unchecked"), "{}", out.stderr);
    assert!(!out.stderr.contains("was resumed twice"), "{}", out.stderr);
    let out = cmd(&["run", "--unchecked", &path]);
    assert_eq!(out.code, 1);
    assert!(
        out.stderr
            .contains("a `once` continuation was resumed twice"),
        "{}",
        out.stderr
    );
}

#[test]
fn run_takes_seed_and_workers() {
    let path = format!("{INTERP}/steal.wf");
    for args in [
        vec!["run", path.as_str()],
        vec!["run", "--seed", "7", "--workers", "1", path.as_str()],
        vec!["run", "--workers", "8", path.as_str()],
    ] {
        let out = cmd(&args);
        assert_eq!(out.code, 0, "{}", out.stderr);
        assert_eq!(out.text, "24856\n");
    }
    assert_eq!(
        usage_error(&["run", "--seed", "x", &path]),
        "--seed needs a number, found `x`"
    );
    assert_eq!(
        usage_error(&["run", "--workers", "0", &path]),
        "--workers needs a number from 1 to 1024, found `0`"
    );
    assert_eq!(usage_error(&["run", "--seed"]), "--seed needs a number");
}

#[test]
fn run_takes_a_quantum() {
    let path = format!("{INTERP}/preempt.wf");
    // With the default quantum the spinning task yields at a back edge, so
    // the second task runs first. With a large quantum it does not yield.
    let out = cmd(&["run", "--workers", "1", &path]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(out.text, "second ran\nspinner done\n");
    let out = cmd(&["run", "--workers", "1", "--quantum", "1000000000", &path]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(out.text, "spinner done\nsecond ran\n");
    assert_eq!(
        usage_error(&["run", "--quantum", "0", &path]),
        "--quantum needs a number from 1"
    );
}

#[test]
fn run_and_test_use_the_ir_engine() {
    let path = format!("{INTERP}/root_handlers.wf");
    let out = cmd(&["run", &path]);
    assert_eq!(out.code, 1);
    assert_eq!(out.text, "rollback 3\n");
    // A program with a handler runs on the IR engine (plan stage I3).
    let out = cmd(&["run", &format!("{INTERP}/effects_log.wf")]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(out.text, "stepped 1 hp=9\nstepped 2 hp=19\n");
    // A program with a scope runs on the IR engine (plan stage I4).
    let out = cmd(&["run", &format!("{INTERP}/scope_join.wf")]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(out.text, "a\nc\nb\n6\n");
    // A program with a body that has no IR (W0303) does not run (plan stage
    // R4 removed the AST engine), and the error tells why.
    for command in ["run", "test"] {
        let out = cmd(&[command, "--unchecked", "tests/programs/12_aliasing.wf"]);
        assert_eq!(out.code, 1, "{command}");
        assert!(
            out.stderr
                .contains("error: not run: the program has no IR: `steal` has no IR"),
            "{command}: {}",
            out.stderr
        );
    }
    let out = cmd(&["test", &format!("{INTERP}/int_width.wf")]);
    assert_eq!(out.code, 1);
    assert!(
        out.text.contains("test values that fit: ok"),
        "{}",
        out.text
    );
    // Plan stage R4 removed `--engine`.
    assert_eq!(
        usage_error(&["run", "--engine=ast", &path]),
        "unknown option `--engine=ast`"
    );
    assert_eq!(
        usage_error(&["run", "--engine", "ir", &path]),
        "unknown option `--engine`"
    );
}

#[test]
fn run_limits_the_workers() {
    let path = root().join(INTERP).join("steal.wf").display().to_string();
    let out = cmd(&["run", "--workers", "1024", &path]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    for n in ["1025", "100000000000", "18446744073709551615"] {
        let args: Vec<String> = ["run", "--workers", n, &path].map(String::from).to_vec();
        let e = run(&args).expect_err(n);
        assert!(e.to_string().contains("1 to 1024"), "{n}: {e}");
    }
}

#[test]
fn a_syntax_error_is_an_error_of_the_program() {
    let dir = scratch("syntax", &[("bad.wf", "fn main() {\n    let x = ;\n}\n")]);
    let file = format!("{dir}/bad.wf");
    let out = cmd(&["check", &file]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.starts_with("error[W0001]: "), "{}", out.text);
    assert!(out.text.contains("bad.wf:2:13"), "{}", out.text);
    assert!(
        out.text.contains("1 error(s), 0 function(s)"),
        "{}",
        out.text
    );
    let json = cmd(&["check", "--json", &file]);
    assert_eq!(json.code, 1);
    assert!(
        json.text
            .starts_with("{\"code\":\"W0001\",\"severity\":\"error\""),
        "{}",
        json.text
    );
    assert!(
        json.text.contains("\"line\":2,\"column\":13"),
        "{}",
        json.text
    );
    for command in ["run", "test", "facts", "agree"] {
        let out = cmd(&[command, &file]);
        assert_eq!(out.code, 1, "{command}");
        assert_eq!(out.text, "", "{command}");
        assert!(
            out.stderr.starts_with("error[W0001]: "),
            "{command}: {}",
            out.stderr
        );
    }
    let out = cmd(&["run", "--unchecked", &file]);
    assert_eq!(out.code, 1);
    // A file that is not there is still a usage error.
    assert_eq!(
        usage_error(&["check", &format!("{dir}/none.wf")]),
        format!("cannot read {dir}/none.wf: no such file or directory")
    );
}

#[test]
fn commands_reject_options_that_they_do_not_take() {
    let path = root()
        .join("tests/programs/01_places.wf")
        .display()
        .to_string();
    for args in [
        vec!["run", "--json", &path],
        vec!["test", "--explain", &path],
        vec!["run", "--rules", "x.dl", &path],
        vec!["check", "--seed", "1", &path],
        vec!["check", "--unchecked", &path],
        vec!["check", "--oracle", &path],
        vec!["deps", "--lib", &path],
        vec!["explain", "--json", "W0301"],
    ] {
        let args: Vec<String> = args.iter().map(|a| (*a).to_string()).collect();
        let e = run(&args).expect_err(&args.join(" "));
        assert!(e.to_string().contains("does not take"), "{e}");
    }
}

#[test]
fn test_notes_a_file_with_no_tests() {
    let out = cmd(&["test", "tests/programs/01_places.wf"]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert!(out.text.contains("0 passed, 0 failed"), "{}", out.text);
    assert!(out.stderr.contains("has no test blocks"), "{}", out.stderr);
}

#[test]
fn profile_flags_win_over_markers() {
    let lib = "tests/programs/15_library.wf";
    assert_eq!(cmd(&["check", lib]).code, 1);
    let bin = cmd(&["check", "--bin", lib]);
    assert!(!bin.text.contains("W0801"), "{}", bin.text);
    let embedded = "tests/programs/19b_no_runtime_bad.wf";
    let rt = cmd(&["check", "--runtime", embedded]);
    assert!(!rt.text.contains("W0803"), "{}", rt.text);
    assert_eq!(rt.code, 0, "{}", rt.text);
}

#[test]
fn check_warns_about_unknown_file_markers() {
    let dir = scratch(
        "markers",
        &[(
            "m.wf",
            "// weft: lib, no-runtime\n// weft: Library\nfn main() {}\n",
        )],
    );
    let out = cmd(&["check", &format!("{dir}/m.wf")]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text
            .contains("warning[W0804]: unknown file marker `lib`"),
        "{}",
        out.text
    );
    assert!(out.text.contains("m.wf:1:10"), "{}", out.text);
    assert!(
        out.text.contains("unknown file marker `Library`"),
        "{}",
        out.text
    );
    assert_eq!(out.text.matches("W0804").count(), 2, "{}", out.text);
}

#[test]
fn run_without_main_fails() {
    let out = cmd(&["run", "tests/programs/01_places.wf"]);
    assert_eq!(out.code, 1);
    assert!(out.stderr.contains("no `fn main`"), "{}", out.stderr);
}

#[test]
fn test_runs_the_test_blocks() {
    let out = cmd(&["test", "tests/programs/10_sim.wf"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert!(out.text.contains("test election survives a partition: ok"));
    assert!(out.text.contains("1 passed, 0 failed"), "{}", out.text);
}

#[test]
fn test_reports_failing_tests() {
    let out = cmd(&["test", &format!("{INTERP}/sim.wf")]);
    assert_eq!(out.code, 1);
    assert!(
        out.text.contains("0s 35s\ntest virtual clock: ok\n"),
        "{}",
        out.text
    );
    assert!(out
        .text
        .contains("test a failing assertion: FAILED: assertion failed: the condition is false"));
    assert!(out
        .text
        .contains("test a failure inside a simulation: FAILED: failed: sim fail"));
    assert!(out.text.contains("3 passed, 2 failed"), "{}", out.text);
}

#[test]
fn test_refuses_a_program_with_errors() {
    let out = cmd(&["test", "tests/programs/02_bad.wf"]);
    assert_eq!(out.code, 1);
    assert!(out.stderr.contains("error[W0301]"), "{}", out.stderr);
    assert!(out.stderr.contains("--unchecked"), "{}", out.stderr);
    let out = cmd(&["test", "--unchecked", "tests/programs/02_bad.wf"]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert!(out.text.contains("0 passed, 0 failed"), "{}", out.text);
}

/// The binary prints the program output to stdout and the log and errors to
/// stderr, and its exit code is the command's code.
#[test]
fn binary_streams_output_and_sets_the_exit_code() {
    let bin = env!("CARGO_BIN_EXE_weft");
    let run_bin = |args: &[&str]| {
        let args: Vec<String> = args
            .iter()
            .map(|a| {
                if a.contains('/') {
                    root().join(a).display().to_string()
                } else {
                    (*a).to_string()
                }
            })
            .collect();
        std::process::Command::new(bin)
            .args(&args)
            .output()
            .expect("weft runs")
    };
    let ok = run_bin(&["run", &format!("{INTERP}/effects_log.wf")]);
    assert_eq!(ok.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&ok.stdout),
        "stepped 1 hp=9\nstepped 2 hp=19\n"
    );
    let bad = run_bin(&["run", &format!("{INTERP}/root_handlers.wf")]);
    assert_eq!(bad.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&bad.stdout), "rollback 3\n");
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(err.contains("starting"), "{err}");
    assert!(err.contains("error: failed: boom"), "{err}");
    let tests = run_bin(&["test", &format!("{INTERP}/sim.wf")]);
    assert_eq!(tests.status.code(), Some(1));
    let usage = run_bin(&["nope"]);
    assert_eq!(usage.status.code(), Some(2));
    let err = String::from_utf8_lossy(&usage.stderr);
    assert!(err.starts_with("error: unknown command `nope`"), "{err}");
    let help = run_bin(&[]);
    assert_eq!(help.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&help.stdout).starts_with("usage: weft"));
}

/// The binary writes the log of a test before the result line of the test.
#[cfg(unix)]
#[test]
fn binary_test_writes_each_log_before_its_result() {
    let dir = scratch(
        "test_log",
        &[(
            "t.wf",
            "test \"logs\" {\n    log.info(\"hello log\")\n    print(\"ok\")\n}\ntest \"after\" {\n    print(\"later\")\n}\n",
        )],
    );
    let bin = env!("CARGO_BIN_EXE_weft");
    let out = std::process::Command::new("sh")
        .arg("-c")
        .arg(format!("'{bin}' test '{dir}/t.wf' 2>&1"))
        .output()
        .expect("sh runs");
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8_lossy(&out.stdout);
    let at = |s: &str| text.find(s).unwrap_or_else(|| panic!("no {s:?} in {text}"));
    assert!(at("info: hello log") < at("test logs: ok"), "{text}");
    assert!(at("test logs: ok") < at("later"), "{text}");
}

#[test]
fn a_dependency_function_with_no_ir_keeps_its_authority() {
    // The body has a type error, so it has no IR. Its row in the `ir`
    // pipeline is the worst case of its declaration, which needs `log` too
    // (plan stage R0i fix): the authority does not get weaker.
    let out = cmd(&["deps", "tests/gate/probes/fixes/r0i/pkg1_deps_noir"]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0901]: dependency `lg` function `note` needs"),
        "{}",
        out.text
    );
    assert!(out.text.contains("log"), "{}", out.text);
}

#[test]
fn deps_sees_effects_that_signatures_hide() {
    let out = cmd(&["deps", "tests/packages/hidden"]);
    assert_eq!(out.code, 1, "{}", out.text);
    // A returned closure has the effects of its maker.
    assert!(
        out.text
            .contains("error[W0901]: dependency `json` function `parse` needs `async, net`"),
        "{}",
        out.text
    );
    // The body counts, not only the stated effects.
    assert!(
        out.text
            .contains("function `quiet` needs `async, log, net`"),
        "{}",
        out.text
    );
    // A private function counts: a public function can call it.
    assert!(out.text.contains("function `helper` needs"), "{}", out.text);
}

#[test]
fn oracle_turns_on_the_strict_run_time_checks() {
    // A reference into a cleared `Vec`: the checker rejects it (W0301). The
    // stock machine prints `<dangling>`; with --oracle the run fails (ADR 0010).
    let dir = scratch(
        "oracle",
        &[(
            "dangling.wf",
            "fn main() {\n    let v = Vec.new()\n    v.push(1)\n    let r = &v[0]\n    v.clear()\n    print(r)\n}\n",
        )],
    );
    let file = format!("{dir}/dangling.wf");
    let out = cmd(&["run", "--unchecked", &file]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(out.text, "<dangling>\n");
    let out = cmd(&["run", "--unchecked", "--oracle", &file]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.stderr.contains("oracle: a read of a freed cell"),
        "{}",
        out.stderr
    );
    // A correct program runs with the checks too.
    let path = root()
        .join("crates/weft-interp/tests/programs/places.wf")
        .display()
        .to_string();
    let out = cmd(&["run", "--oracle", &path]);
    assert_eq!(out.code, 0, "{}", out.stderr);
}

#[test]
fn a_refused_program_gets_w0708_with_a_note() {
    // Each group is on by default (stage F20, plan §2.6): a program with a
    // construct that the fact generator does not support yet (a clause that
    // gives the callee a function value that can race, a fallback of stage
    // F16 that stage R0h keeps; from stage R0k-a2 only in a recursive callee,
    // which gets no copy; a
    // handler in a closure body is in scope from stage R0d) is refused
    // (W0708, ADR 0016), and the command says why on standard error. A clean program
    // with a task that runs a callback more than once (`nested_run.wf`)
    // is refused too (stage R0j: the `ir` pipeline checks such a program
    // only if it rejects it; until stage R0k-c2 this program had a `multi`
    // operation of a handler of a caller in a clause, which is in scope now;
    // from stage R0z Z9a a spawn has a second node of the run, so the task is
    // a branch of a `fork`, which has none).
    let dir = scratch(
        "fallback",
        &[
            (
                "nested_bad.wf",
                "effect Get { fn get() -> fn() }\nfn run_it(n: u64) / Get { if n > 0 { run_it(n - 1) } else { let g = get(); g() } }\nfn quiet() { let u = Vec.new(); u.push(1); handle Get { fn get() { resume(|| u.clear()) } } in { run_it(1) } }\nfn bad() {\n    let v = [1]\n    let w = v\n    quiet()\n    print(v.len())\n}\nfn main() { bad() }\n",
            ),
            (
                "nested_run.wf",
                "fn twice(f: fn()) { f(); f() }\nfn main() / par { let c = 1\n let f = || print(c)\n let _ = fork(|| twice(f), || print(2)) }\ntest \"again\" { let c = 1\n let f = || print(c)\n let _ = fork(|| twice(f), || print(2)) }\n",
            ),
        ],
    );
    let path = format!("{dir}/nested_bad.wf");
    let path = path.as_str();
    let out = cmd(&["check", path]);
    assert!(out.text.starts_with("error[W0708]"), "{}", out.text);
    assert_eq!(out.code, 1, "{}", out.text);
    let note = "note: the checker refuses the program (W0708): the fact generator does not support group D";
    assert!(out.stderr.starts_with(note), "{}", out.stderr);
    assert_eq!(out.stderr.lines().count(), 1, "{}", out.stderr);
    let out = cmd(&["check", "--json", path]);
    assert!(out.text.starts_with("{\"code\""), "{}", out.text);
    assert!(
        out.stderr.starts_with("note: the checker refuses"),
        "{}",
        out.stderr
    );
    // Each command that checks writes the note. `nested_run.wf` is refused
    // too.
    let run = format!("{dir}/nested_run.wf");
    let rules = "examples/lints/ref_across_abort.dl";
    for args in [
        vec!["facts", path, "bad"],
        vec!["agree", path],
        vec!["lint", "--rules", rules, path],
        vec!["run", run.as_str()],
        vec!["test", run.as_str()],
    ] {
        let out = cmd(&args);
        assert!(
            out.stderr
                .contains("note: the checker refuses the program (W0708)"),
            "{args:?}: {}",
            out.stderr
        );
    }
    // A refused program has no facts.
    let out = cmd(&["facts", path]);
    assert!(out.text.is_empty(), "{}", out.text);
    // The switch `--facts` is gone (plan stage R3).
    assert_eq!(
        usage_error(&["check", "--facts=ir", path]),
        "unknown option `--facts=ir`"
    );
}

#[test]
fn groups_put_a_program_in_scope_of_the_ir_pipeline() {
    // A program with no call: with group A on, the ir pipeline checks it.
    let dir = scratch(
        "groups",
        &[(
            "no_calls.wf",
            "fn f() -> u64 {\n    let x = 1\n    let r = &x\n    x = 2\n    print(r)\n    x\n}\n",
        )],
    );
    let path = format!("{dir}/no_calls.wf");
    let out = cmd(&["agree", "--groups=A", &path]);
    assert_eq!(out.code, 0, "{}{}", out.text, out.stderr);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    assert!(out.text.starts_with("agree: "), "{}", out.text);
    let out = cmd(&["check", "--groups", "A", &path]);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    let facts = cmd(&["facts", "--groups=A", &path, "f"]);
    assert!(facts.text.contains("rebound_at("), "{}", facts.text);
    // Group A is on by default (stage F8): the ir pipeline checks the
    // program with no `--groups`. With `--groups=B` group A is off.
    let out = cmd(&["agree", &path]);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    assert_eq!(out.text, cmd(&["agree", "--groups=A", &path]).text);
    let out = cmd(&["agree", "--groups=B", &path]);
    assert!(
        out.stderr.contains("the program uses group A"),
        "{}",
        out.stderr
    );
    // A call of a function with no stated row is in scope (stage F6), and
    // so is a cleanup chain with an `on abort` function (stage F7).
    let out = cmd(&["agree", "--groups=A", "tests/programs/02_bad.wf"]);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    let dir = scratch(
        "groups_on_abort",
        &[(
            "on_abort.wf",
            "linear struct Tx { id: u64 }\n    on abort = undo\nfn undo(t: Tx) { let Tx(i) = t }\nfn g() { print(1) }\nfn f() {\n    let t = Tx { id: 1 }\n    g()\n    let Tx(i) = t\n}\n",
        )],
    );
    let out = cmd(&["agree", "--groups=A", &format!("{dir}/on_abort.wf")]);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
    assert!(out.text.starts_with("agree: "), "{}", out.text);
    assert_eq!(
        usage_error(&["check", "--groups=G", &path]),
        "--groups needs construct groups from A to F, found `G`: `G` is not a construct group (A to F)"
    );
}

#[test]
fn a_borrow_of_plain_data_gives_no_error_in_the_ir_pipeline() {
    // `docs/ir.md` 5.10: `temp_copy` of `tests/programs/32_temporaries.wf`
    // and other borrows of plain data, in a program with no call (group A).
    let src = "struct P { x: u64, y: u64 }\n\
        fn temp_copy() {\n    let r = &1\n    print(r)\n}\n\
        fn forms(c: bool) {\n\
        \x20   let a = &\"s\"\n    let b = &true\n    let u = &()\n    let d = &2.s\n\
        \x20   let t = &(1, 2)\n    let p = &P { x: 1, y: 2 }\n    let f = &(3, 4).0\n\
        \x20   let k = 0\n    let r = &k\n    if c { r = &5 }\n\
        \x20   print(a)\n    print(b)\n    print(u)\n    print(d)\n\
        \x20   print(t.0)\n    print(p.x)\n    print(f)\n    print(r)\n}\n";
    let dir = scratch("promoted", &[("plain.wf", src)]);
    let path = format!("{dir}/plain.wf");
    let ir = cmd(&["check", "--groups=A", &path]);
    assert!(
        ir.stderr.is_empty(),
        "the program is not in scope: {}",
        ir.stderr
    );
    assert_eq!(ir.code, 0, "{}", ir.text);
    assert!(!ir.text.contains("error["), "{}", ir.text);
}

/// `--fact-oracle` runs the fact oracle on the IR engine and writes what it
/// checked; `--ir-trace` writes each step of the IR trace (stage F9).
#[test]
fn the_fact_oracle_and_the_ir_trace_write_notes() {
    let path = format!("{INTERP}/rc_cycle.wf");
    let out = cmd(&["run", "--fact-oracle", "--ir-trace", &path]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert!(
        out.stderr.contains("note: --fact-oracle: 1 frame(s)"),
        "{}",
        out.stderr
    );
    assert!(out.stderr.contains("ir-trace: frame 1 b"), "{}", out.stderr);
    // A local handler (plan stage F14): the oracle checks the handled body
    // and the clause in the component of the site.
    let handled = format!("{INTERP}/effects_log.wf");
    let checked = cmd(&["run", "--fact-oracle", &handled]);
    assert_eq!(checked.code, 0, "{}", checked.stderr);
    assert!(
        checked.stderr.contains("note: --fact-oracle: 7 frame(s)"),
        "{}",
        checked.stderr
    );
    // A `multi` handler (plan stage F16): the oracle checks the program.
    let multi = format!("{INTERP}/multi_choose.wf");
    let looped = cmd(&["run", "--fact-oracle", &multi]);
    assert_eq!(looped.code, 0, "{}", looped.stderr);
    assert!(
        looped.stderr.contains("note: --fact-oracle: 7 frame(s)"),
        "{}",
        looped.stderr
    );
    // A `fork` (plan stage F19): the oracle checks the program.
    let task = format!("{INTERP}/fork.wf");
    let forked = cmd(&["run", "--fact-oracle", &task]);
    assert_eq!(forked.code, 0, "{}", forked.stderr);
    assert!(
        forked.stderr.contains("note: --fact-oracle: 16 frame(s)"),
        "{}",
        forked.stderr
    );
    // A program that is not in scope (a task that runs a callback more than
    // once, a fallback of stage R0j; a `multi` operation of a handler of a
    // caller in a clause is in scope from stage R0k-c2; from stage R0z Z9a
    // the task is a branch of a `fork`, which has no second node of the run):
    // the checker refuses it (W0708), and with `--unchecked` the oracle
    // checks nothing.
    let dir = scratch(
        "fact_oracle_out",
        &[(
            "again.wf",
            "fn twice(f: fn()) { f(); f() }\nfn main() / par { let c = 1\n let f = || print(c)\n let _ = fork(|| twice(f), || print(2)) }\n",
        )],
    );
    let nested = format!("{dir}/again.wf");
    let out = cmd(&["run", "--fact-oracle", &nested]);
    assert!(out.stderr.contains("error[W0708]"), "{}", out.stderr);
    let out = cmd(&["run", "--fact-oracle", "--unchecked", &nested]);
    assert!(
        out.stderr.contains("the oracle checks nothing"),
        "{}",
        out.stderr
    );
}

/// The temporary of a branch ends before the join (`docs/ir.md` 5.12), so
/// `check` rejects the program.
#[test]
fn a_branch_temporary_ends_before_the_join() {
    let path = "tests/programs/164_branch_temporaries.wf";
    let out = cmd(&["check", path]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0301]"), "{}", out.text);
}

/// The IR reads a place operand where it is written (choice A, `docs/ir.md`
/// 5.1.1): `x + { x = 5; 1 }` gives 2.
#[test]
fn the_ir_reads_a_place_operand_where_it_is_written() {
    let path = "tests/gate/probes/ir/probes/p1_late_operand.wf";
    let out = cmd(&["run", path]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(out.text, "2\n");
}

/// `check --reasons` for a program that the view of the copies of the
/// closure runs of plan stage R0z C16 checks: plan stage R0zrm removed the
/// refusal R-WERR, so the view decides, with no note of a refusal.
#[test]
fn check_reasons_has_no_refusal_r_werr() {
    for path in [
        "tests/gate/probes/fixes/r0zc16/w01_uncalled_borrow_ok.wf",
        "tests/gate/probes/fixes/r0zc16/l01_old_fp_after_resume_ok.wf",
        "tests/gate/probes/fixes/r0zc16/d02_fp_hides_real_bad.wf",
    ] {
        let out = cmd(&["check", "--reasons", path]);
        assert!(!out.stderr.contains("R-WERR"), "{path}: {}", out.stderr);
        assert!(
            !out.stderr.contains("the old pipeline checks the program"),
            "{path}: {}",
            out.stderr
        );
    }
    // From program 533 on, the closure that no code runs in `c16_c2_nested_ok`
    // runs no clause (`factgen::unrun`), so the copies of the callees give
    // full facts, and the program needs no view of the closure runs.
    let out = cmd(&[
        "check",
        "--reasons",
        "tests/gate/probes/fixes/r0kb1/c16_c2_nested_ok.wf",
    ]);
    assert!(!out.stderr.contains("R-WERR"), "{}", out.stderr);
    assert!(
        out.stderr
            .contains("with the copies of the callees: no reason"),
        "{}",
        out.stderr
    );
    // A program that still takes the view.
    let out = cmd(&[
        "check",
        "--reasons",
        "tests/gate/probes/fixes/r0zc16/a12_kept_new_value_ok.wf",
    ]);
    assert!(!out.stderr.contains("R-WERR"), "{}", out.stderr);
    assert!(
        out.stderr
            .contains("with the copies of the closure runs: no reason"),
        "{}",
        out.stderr
    );
}

/// A program whose bodies each have a proof of W0301 (track P gap 1).
const PROVED: &str = "struct Entity { hp: u64 }
fn heal(e: &Entity) / mut(e.hp) { e.hp = e.hp + 1 }
fn main() {
    let e = Entity { hp: 1 }
    heal(&e)
    print(e.hp)
}
";

/// A program with a body outside the fragment of the proof: a change of a
/// part of the object of an `Rc` handle, then a result through the handle
/// with a wildcard group (`n..`). The mirror has no reference for the
/// change. (A borrow through an `Rc` handle whose result has a wildcard
/// group, the example before, is now a borrow through the handle at each
/// depth: in the proof.)
const OUTSIDE: &str = "enum N { One(u64), Many(Vec<u64>), Nop }
struct C { n: N, k: u64 }
fn part(n: &N) -> Option<&u64 in n..> { match n { Many(x) => Some(&x[0]), _ => None } }
fn or<T>(o: Option<T>, d: T) -> T { match o { Some(q) => q, None => d } }
fn pick(c: bool) / mut(C.n) {
    let v: Vec<u64> = [1, 2]
    let h = Rc.new(C { n: Nop, k: 0 })
    let r = &v[0]
    h.n = Many([4, 5])
    r = or(part(&h.n), r)
}
fn main() { pick(true) }
";

/// A reference with two places after a join. The proof covers it (B1m).
const JOINED: &str = "struct P { a: u64, b: u64 }
fn pick(c: bool) {
    let p = P { a: 1, b: 2 }
    let r = if c { &p.a } else { &p.b }
    print(r)
}
fn main() { pick(true) }
";

/// A program with linear values: the effects proof holds for each body. An
/// abort of `risky` ends `tx`, which has `on abort`.
const EFFECTS: &str = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin() -> Tx { Tx { id: 1 } }
fn risky() / fail { fail(\"no\") }
fn safe() / fail {
    let tx = begin()
    risky()
    rollback(tx)
}
";

/// A program with a task: the entry body of `run` and the closure body of
/// the task have the two proofs.
const TASK: &str = "fn work() -> u64 { 1 }
fn run() {
    scope { s =>
        let h = s.spawn(|| work())
        print(h.join())
    }
}
";

/// A local handler whose clause does not resume: the clause stops the abort
/// of the handled body. The effects fragment has it.
const STOP: &str = "effect Stop { fn stop() }
fn work() / Stop { stop() }
fn run() {
    handle Stop { fn stop() { print(0) } } in work()
}
";

/// The clause of `fail` consumes a linear value of the handle site. A
/// local handler spares the value at the `fail`. The mirror with no frames
/// for the local handlers counts it at the suspension, and the effects
/// proof holds.
const SPARE: &str = "linear struct Tx { id: u64 }
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin() -> Tx { Tx { id: 1 } }
fn run() {
    let tx = begin()
    handle Fail { fn fail(m) { rollback(tx) } } in { fail(\"x\") }
}
";

/// `t` has no value before the two `handle`s. The handled body of each
/// `handle` gives it a new value, and a clause of `Fail` can stop each
/// body. The value is a value of two handled bodies side by side, and the
/// abort to a clause of `Fail` can keep it live after each `handle`: the
/// body is out of the effects fragment.
const SHARE: &str = "linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(tx: Tx) { let Tx(i) = tx }
fn begin() -> Tx { Tx { id: 1 } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
fn maybe(c: bool) / fail { if c { fail(\"x\") } }
fn run(c: bool) {
    let t: Option<Tx>
    handle Fail { fn fail(m) { print(m) } } in {
        t = Some(begin())
        maybe(c)
    }
    handle Fail { fn fail(m) { print(m) } } in {
        eat(t)
        t = Some(begin())
        maybe(c)
    }
    eat(t)
}
";

#[test]
fn proof_coverage_proves_a_reference_with_two_places() {
    let dir = scratch("proof_joined", &[("joined.wf", JOINED)]);
    let path = format!("{dir}/joined.wf");
    let out = cmd(&["check", "--require-proof", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert!(
        out.text.contains("proof: `pick`: proved: 1 of 1 bodies"),
        "{}",
        out.text
    );
}

#[test]
fn proof_coverage_shows_a_proved_program() {
    let dir = scratch("proof_proved", &[("proved.wf", PROVED)]);
    let path = format!("{dir}/proved.wf");
    let plain = cmd(&["check", &path]);
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains("proof: `heal`: proved: 1 of 1 bodies"),
        "{}",
        out.text
    );
    assert!(
        out.text.contains("proof: `main`: proved: 1 of 1 bodies"),
        "{}",
        out.text
    );
    assert!(
        out.text
            .contains("proof coverage: 2 of 2 bodies proved (2 of 2 functions), 0 disagreement(s); borrowing 2 of 2, effects 2 of 2 bodies"),
        "{}",
        out.text
    );
    // The default output does not change: the proof lines come before the
    // summary line of the check.
    let rest: Vec<&str> = out
        .text
        .lines()
        .filter(|l| !l.starts_with("proof"))
        .collect();
    let plain_lines: Vec<&str> = plain.text.lines().collect();
    assert_eq!(rest, plain_lines);
    // --require-proof accepts the program.
    let out = cmd(&["check", "--require-proof", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert_eq!(out.text, plain.text);
}

#[test]
fn proof_coverage_shows_a_body_outside_the_fragment() {
    let dir = scratch("proof_outside", &[("outside.wf", OUTSIDE)]);
    let path = format!("{dir}/outside.wf");
    let out = cmd(&["check", "--proof-coverage", &path]);
    // The proof coverage alone refuses nothing.
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains(
            "proof: `pick`: unproved: 0 of 1 bodies (borrowing 0, effects 1); body 0: borrowing: a change of a place with no reference to it"
        ),
        "{}",
        out.text
    );
    assert!(
        out.text
            .contains("proof coverage: 3 of 4 bodies proved (3 of 4 functions), 0 disagreement(s); borrowing 3 of 4, effects 4 of 4 bodies"),
        "{}",
        out.text
    );
    let out = cmd(&["check", "--json", "--proof-coverage", &path]);
    assert!(
        out.text.contains(
            "{\"proof\":{\"function\":\"pick\",\"proved\":false,\"bodies\":1,\"proved_bodies\":0,\"borrowing_bodies\":0,\"effects_bodies\":1,\"unproved\":{\"body\":0,\"certificate\":\"borrowing\",\"kind\":\"outside\""
        ),
        "{}",
        out.text
    );
    assert!(
        out.text
            .contains("{\"proof_coverage\":{\"proved_bodies\":3,\"bodies\":4,\"borrowing_bodies\":3,\"effects_bodies\":4,"),
        "{}",
        out.text
    );
}

#[test]
fn require_proof_refuses_a_body_with_no_proof_with_w0709() {
    let dir = scratch("proof_require", &[("outside.wf", OUTSIDE)]);
    let path = format!("{dir}/outside.wf");
    let out = cmd(&["check", "--require-proof", &path]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text.starts_with(
            "error[W0709]: `pick` has no proof of W0301: its body is outside the proof (a change of a place with no reference to it)"
        ),
        "{}",
        out.text
    );
    assert_eq!(out.text.matches("W0709").count(), 1, "{}", out.text);
    assert!(
        out.text.contains("1 error(s), 4 function(s) checked"),
        "{}",
        out.text
    );
    // A function that the checker rejects with W0301 gets no W0709: the
    // checker and the proof agree, and W0301 already rejects it.
    let out = cmd(&["check", "--require-proof", "tests/programs/02_bad.wf"]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0301]"), "{}", out.text);
    assert!(!out.text.contains("W0709"), "{}", out.text);
    let out = cmd(&["explain", "W0709"]);
    assert!(
        out.text.starts_with("W0709: no proof certificate"),
        "{}",
        out.text
    );
    // `run` does not take the options of the proof.
    let e = usage_error(&["run", "--require-proof", &path]);
    assert!(e.contains("does not take --require-proof"), "{e}");
}

#[test]
fn proof_coverage_shows_a_body_with_an_effects_proof() {
    let dir = scratch("proof_effects", &[("effects.wf", EFFECTS)]);
    let path = format!("{dir}/effects.wf");
    let plain = cmd(&["check", &path]);
    assert_eq!(plain.code, 0, "{}", plain.text);
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains("proof: `safe`: proved: 1 of 1 bodies"),
        "{}",
        out.text
    );
    assert!(
        out.text.contains(
            "proof coverage: 4 of 4 bodies proved (4 of 4 functions), 0 disagreement(s); borrowing 4 of 4, effects 4 of 4 bodies"
        ),
        "{}",
        out.text
    );
    let out = cmd(&["check", "--require-proof", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert_eq!(out.text, plain.text);
}

#[test]
fn proof_coverage_shows_a_body_outside_the_effects_proof() {
    // A body that starts a task is in the effects fragment.
    let dir = scratch("proof_task", &[("task.wf", TASK)]);
    let path = format!("{dir}/task.wf");
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains("proof: `run`: proved: 2 of 2 bodies"),
        "{}",
        out.text
    );
    // A clause that stops the abort of its handled body is in the effects
    // fragment too.
    let dir = scratch("proof_stop", &[("stop.wf", STOP)]);
    let path = format!("{dir}/stop.wf");
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains("proof: `run`: proved: 2 of 2 bodies"),
        "{}",
        out.text
    );
    let dir = scratch("proof_spare", &[("spare.wf", SPARE)]);
    let path = format!("{dir}/spare.wf");
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains("proof: `run`: proved: 2 of 2 bodies"),
        "{}",
        out.text
    );
    let dir = scratch("proof_share", &[("share.wf", SHARE)]);
    let path = format!("{dir}/share.wf");
    let out = cmd(&["check", "--proof-coverage", &path]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains(
            "proof: `run`: unproved: 2 of 3 bodies (borrowing 3, effects 2); body 0: effects: a linear value of a handled body and its site"
        ),
        "{}",
        out.text
    );
    let out = cmd(&["check", "--json", "--proof-coverage", &path]);
    assert!(
        out.text.contains(
            "\"unproved\":{\"body\":0,\"certificate\":\"effects\",\"kind\":\"outside\",\"reason\":\"a linear value of a handled body and its site\"}"
        ),
        "{}",
        out.text
    );
}

#[test]
fn require_proof_refuses_a_body_with_no_effects_proof_with_w0709() {
    let dir = scratch("proof_require_effects", &[("share.wf", SHARE)]);
    let path = format!("{dir}/share.wf");
    let out = cmd(&["check", "--require-proof", &path]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text.starts_with(
            "error[W0709]: `run` has no proof of the effects rules (W0302, W0501, W0502, W0503, W0601, W0602): its body is outside the effects proof (a linear value of a handled body and its site)"
        ),
        "{}",
        out.text
    );
    assert_eq!(out.text.matches("W0709").count(), 1, "{}", out.text);
    // A function that the checker rejects with an effects error, and whose
    // effects mirror fails, gets no W0709 for the effects proof.
    let out = cmd(&[
        "check",
        "--proof-coverage",
        "--require-proof",
        "tests/programs/04b_linear_bad.wf",
    ]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0601]"), "{}", out.text);
    assert!(
        out.text
            .contains("unproved (the checker rejects it with an effects error)"),
        "{}",
        out.text
    );
    let out = cmd(&["explain", "W0709"]);
    assert!(out.text.contains("eff_check"), "{}", out.text);
}
