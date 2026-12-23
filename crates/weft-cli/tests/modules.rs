//! Tests of module files: `mod name` loads `name.wf` or `name/mod.wf`
//! (ADR 0015).

#![allow(clippy::unwrap_used, clippy::expect_used)]

use weft_cli::run;

fn cmd(args: &[&str]) -> weft_cli::Output {
    let args: Vec<String> = args.iter().map(|a| (*a).to_string()).collect();
    run(&args).expect("command runs")
}

/// Writes `files` into a new directory for one test, and returns its path.
fn scratch(name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("modules")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    dir
}

fn s(p: &std::path::Path) -> String {
    p.display().to_string()
}

const LOGGER: &str = "pub fn info(msg: String) / io {\n    print(\"[info] {msg}\")\n}\n";

#[test]
fn a_module_file_next_to_the_root_file_loads() {
    let dir = scratch(
        "flat",
        &[
            (
                "main.wf",
                "mod logger\n\nfn main() {\n    logger.info(\"hi\")\n}\n",
            ),
            ("logger.wf", LOGGER),
        ],
    );
    let main = s(&dir.join("main.wf"));
    let out = cmd(&["check", &main]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(
        out.text.contains("0 error(s), 2 function(s) checked"),
        "{}",
        out.text
    );
    let out = cmd(&["run", &main, "--seed", "1"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "[info] hi\n");
}

#[test]
fn a_semicolon_after_the_module_name_is_allowed() {
    let dir = scratch(
        "semicolon",
        &[
            (
                "main.wf",
                "mod logger;\nfn main() {\n    logger.info(\"hi\")\n}\n",
            ),
            ("logger.wf", LOGGER),
        ],
    );
    let out = cmd(&["run", &s(&dir.join("main.wf")), "--seed", "1"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "[info] hi\n");
}

#[test]
fn a_mod_wf_file_loads_and_its_module_files_are_next_to_it() {
    let dir = scratch(
        "nested",
        &[
            (
                "main.wf",
                "mod logger\n\nfn main() {\n    logger.info(\"hi\")\n    print(logger.format.width())\n}\n",
            ),
            (
                "logger/mod.wf",
                "pub mod format\n\npub fn info(msg: String) / io {\n    print(format.line(msg))\n}\n",
            ),
            (
                "logger/format.wf",
                "pub fn line(msg: String) -> String {\n    \"[info] {msg}\"\n}\npub fn width() -> u64 { 6 }\n",
            ),
        ],
    );
    let out = cmd(&["run", &s(&dir.join("main.wf")), "--seed", "1"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "[info] hi\n6\n");
}

#[test]
fn the_module_files_of_a_flat_module_file_are_in_its_directory() {
    // As in Rust: `logger.wf` keeps its module files in `logger/`.
    let dir = scratch(
        "flat_child",
        &[
            (
                "main.wf",
                "mod logger\nfn main() {\n    print(logger.format.width())\n}\n",
            ),
            ("logger.wf", "pub mod format\n"),
            ("logger/format.wf", "pub fn width() -> u64 { 6 }\n"),
        ],
    );
    let out = cmd(&["run", &s(&dir.join("main.wf")), "--seed", "1"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "6\n");
}

#[test]
fn a_module_in_braces_adds_a_directory() {
    let dir = scratch(
        "inline_parent",
        &[
            (
                "main.wf",
                "mod net {\n    pub mod http\n}\nfn main() {\n    print(net.http.port())\n}\n",
            ),
            ("net/http.wf", "pub fn port() -> u64 { 80 }\n"),
        ],
    );
    let out = cmd(&["run", &s(&dir.join("main.wf")), "--seed", "1"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "80\n");
}

#[test]
fn a_package_and_a_dependency_load_module_files() {
    let dir = scratch(
        "package",
        &[
            (
                "weft.toml",
                "[package]\nname = \"app\"\n\n[dependencies.json]\npath = \"deps/json\"\nauthority = []\n",
            ),
            (
                "src/main.wf",
                "mod logger\nfn main() {\n    logger.info(\"n={json.parse(\"x\")}\")\n}\n",
            ),
            ("src/logger.wf", LOGGER),
            ("deps/json/src/lib.wf", "mod lexer\npub fn parse(t: String) -> u64 { lexer.count(t) }\n"),
            ("deps/json/src/lexer/mod.wf", "pub fn count(t: String) -> u64 { 3 }\n"),
        ],
    );
    let out = cmd(&["run", &s(&dir), "--seed", "1"]);
    assert_eq!(out.code, 0, "{} {}", out.text, out.stderr);
    assert_eq!(out.text, "[info] n=3\n");
}

#[test]
fn a_diagnostic_in_a_module_file_names_that_file_and_its_line() {
    let dir = scratch(
        "diag_location",
        &[
            (
                "main.wf",
                "mod logger\nfn main() {\n    logger.info(\"x\")\n}\n",
            ),
            // `nope` is not a name.
            (
                "logger.wf",
                "\n\npub fn info(msg: String) {\n    nope(msg)\n}\n",
            ),
        ],
    );
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    let at = s(&dir.join("logger.wf"));
    assert!(out.text.contains("error[W0101]"), "{}", out.text);
    assert!(out.text.contains(&format!("--> {at}:4:5")), "{}", out.text);
    let json = cmd(&["check", "--json", &s(&dir.join("main.wf"))]);
    assert!(
        json.text
            .contains(&format!("\"file\":\"{at}\",\"line\":4,")),
        "{}",
        json.text
    );
}

#[test]
fn a_run_time_error_in_a_module_file_names_that_file() {
    let dir = scratch(
        "run_error",
        &[
            (
                "main.wf",
                "mod math\nfn main() {\n    print(math.div(1, 0))\n}\n",
            ),
            (
                "math.wf",
                "pub fn div(a: u64, b: u64) -> u64 {\n    a / b\n}\n",
            ),
        ],
    );
    let out = cmd(&["run", &s(&dir.join("main.wf")), "--seed", "1"]);
    assert_ne!(out.code, 0);
    let at = s(&dir.join("math.wf"));
    let all = format!("{}{}", out.text, out.stderr);
    assert!(all.contains(&format!("--> {at}:2:5")), "{all}");
}

#[test]
fn a_syntax_error_in_a_module_file_names_that_file() {
    let dir = scratch(
        "syntax",
        &[
            ("main.wf", "mod logger\nfn main() {}\n"),
            ("logger.wf", "pub fn f() {\n    let x =\n}\n"),
        ],
    );
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0001]"), "{}", out.text);
    assert!(
        out.text
            .contains(&format!("--> {}:3:1", s(&dir.join("logger.wf")))),
        "{}",
        out.text
    );
}

#[test]
fn a_missing_module_file_is_w0903() {
    let dir = scratch("missing", &[("main.wf", "fn main() {}\nmod logger\n")]);
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0903]: module `logger` has no file"),
        "{}",
        out.text
    );
    assert!(
        out.text
            .contains(&format!("--> {}:2:5", s(&dir.join("main.wf")))),
        "{}",
        out.text
    );
    assert!(out.text.contains("logger/mod.wf"), "{}", out.text);
}

#[test]
fn a_module_with_two_files_is_w0904() {
    let dir = scratch(
        "both",
        &[
            ("main.wf", "mod logger\nfn main() {}\n"),
            ("logger.wf", LOGGER),
            ("logger/mod.wf", LOGGER),
        ],
    );
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0904]: module `logger` has two files"),
        "{}",
        out.text
    );
}

#[cfg(unix)]
#[test]
fn a_file_that_two_modules_load_is_w0905() {
    let dir = scratch(
        "twice",
        &[
            ("main.wf", "mod a\nmod b\nfn main() {}\n"),
            ("a.wf", "pub fn f() {}\n"),
        ],
    );
    std::os::unix::fs::symlink(dir.join("a.wf"), dir.join("b.wf")).unwrap();
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0905]"), "{}", out.text);
    assert!(
        out.text.contains("the other `mod` that loads it  (line 1)"),
        "{}",
        out.text
    );
}

#[cfg(unix)]
#[test]
fn a_module_that_loads_its_own_directory_again_is_w0905() {
    // A link back to a parent directory makes a cycle. The loader stops at the
    // first file that it reads again.
    let dir = scratch(
        "cycle",
        &[
            ("main.wf", "mod a\nfn main() {}\n"),
            ("a/mod.wf", "mod again\n"),
        ],
    );
    std::os::unix::fs::symlink(dir.join("a"), dir.join("a/again")).unwrap();
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0905]"), "{}", out.text);
}

#[cfg(unix)]
#[test]
fn the_root_file_cannot_be_a_module() {
    let dir = scratch("root_again", &[("main.wf", "mod me\nfn main() {}\n")]);
    std::os::unix::fs::symlink(dir.join("main.wf"), dir.join("me.wf")).unwrap();
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains("error[W0905]"), "{}", out.text);
    assert!(out.text.contains("it is the root file"), "{}", out.text);
}

#[test]
fn file_markers_come_from_the_root_file_only() {
    // A marker in a module file does not change the options of the program.
    let dir = scratch(
        "markers",
        &[
            ("main.wf", "mod util\nfn main() {}\n"),
            ("util.wf", "// weft: libary\npub fn f() {}\n"),
        ],
    );
    let out = cmd(&["check", &s(&dir.join("main.wf"))]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert!(!out.text.contains("W0804"), "{}", out.text);
}

#[test]
fn explain_lists_w0903_w0904_and_w0905() {
    for code in ["W0903", "W0904", "W0905"] {
        let out = cmd(&["explain", code]);
        assert_eq!(out.code, 0, "{code}: {}", out.text);
        assert!(out.text.contains(code), "{}", out.text);
    }
}
