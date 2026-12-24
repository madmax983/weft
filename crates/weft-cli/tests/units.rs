//! Tests of names and effects across the units of a package.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use weft_cli::run;

fn cmd(args: &[&str]) -> weft_cli::Output {
    let args: Vec<String> = args.iter().map(|a| (*a).to_string()).collect();
    run(&args).expect("command runs")
}

/// Writes `files` into a new directory for one test, and returns its path.
fn scratch(name: &str, files: &[(&str, &str)]) -> String {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("units")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    dir.display().to_string()
}

const MANIFEST: &str =
    "[package]\nname = \"app\"\n\n[dependencies.json]\npath = \"deps/json\"\nauthority = []\n";

const LIB: &str = "pub fn parse(text: String) -> u64 { size(text) }\n\
fn size(text: String) -> u64 { 3 }\n\
pub struct Doc { n: u64 }\n\
impl Doc {\n    pub fn len(self) -> u64 { self.n }\n    fn secret(self) -> u64 { self.n }\n}\n\
pub fn doc() -> Doc { Doc { n: 1 } }\n";

#[test]
fn the_project_cannot_name_a_private_function_of_a_dependency() {
    let pkg = scratch(
        "private_call",
        &[
            ("weft.toml", MANIFEST),
            (
                "src/main.wf",
                "fn main() {\n    print(json.size(\"x\"))\n    let f = json.size\n    let d = json.doc()\n    print(d.secret())\n}\n",
            ),
            ("deps/json/src/lib.wf", LIB),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    let private = out
        .text
        .lines()
        .filter(|l| l.starts_with("error[W0122]") && l.contains("is private"))
        .count();
    assert_eq!(private, 3, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0122]: `size` is private to module `json`"),
        "{}",
        out.text
    );
}

#[test]
fn the_project_cannot_name_private_parts_of_a_dependency() {
    // ADR 0027: a field, a type and a module, as a function. The private
    // helper of a dependency is open to the modules inside it.
    let lib = "pub struct Date { m: i64, pub y: i64 }\n\
struct Raw { pub n: i64 }\n\
mod inner { pub fn f() -> i64 { helper() } }\n\
pub mod open { pub fn f() -> i64 { inner.f() } }\n\
fn helper() -> i64 { 1 }\n\
pub fn date() -> Date { Date { m: 1, y: 2 } }\n";
    let main = "fn main() {\n    let d = json.date()\n    print(d.y + json.open.f())\n    d.m = 13\n    let e = json.Date(13, 1)\n    print(json.inner.f())\n}\nfn raw(r: json.Raw) {}\n";
    let pkg = scratch(
        "private_parts",
        &[
            ("weft.toml", MANIFEST),
            ("src/main.wf", main),
            ("deps/json/src/lib.wf", lib),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    for want in [
        "error[W0122]: field `m` of `Date` is private to module `json`",
        "error[W0122]: cannot make `Date` here: its field `m` is private to module `json`",
        "error[W0122]: `inner` is private to module `json`",
        "error[W0122]: `json.Raw` is private to module `json`",
    ] {
        assert!(out.text.contains(want), "missing `{want}`:\n{}", out.text);
    }
    let errors = out.text.lines().filter(|l| l.starts_with("error")).count();
    assert_eq!(errors, 4, "{}", out.text);
}

#[test]
fn the_project_can_name_a_public_function_of_a_dependency() {
    let pkg = scratch(
        "public_call",
        &[
            ("weft.toml", MANIFEST),
            (
                "src/main.wf",
                "fn main() {\n    print(json.parse(\"x\"))\n    let f = json.parse\n    let d = json.doc()\n    print(d.len())\n}\n",
            ),
            ("deps/json/src/lib.wf", LIB),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 0, "{}", out.text);
}

#[test]
fn a_user_effect_of_a_dependency_needs_no_authority() {
    // The dependency defines its own `Log`. It is not the standard `log`.
    let pkg = scratch(
        "user_effect_authority",
        &[
            ("weft.toml", MANIFEST),
            ("src/main.wf", "fn main() {\n    print(1)\n}\n"),
            (
                "deps/json/src/lib.wf",
                "effect Log { fn log(msg: String) }\n\
pub fn quiet() / Log { log(\"x\") }\n\
pub fn loud() / log { log.info(\"x\") }\n",
            ),
        ],
    );
    let out = cmd(&["deps", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0901]: dependency `json` function `loud` needs `log`"),
        "{}",
        out.text
    );
    assert!(!out.text.contains("function `quiet` needs"), "{}", out.text);
}

const NOTE_LIB: &str = "pub effect Note { fn note(x: u64) }\n\
effect Secret { fn secret(x: u64) }\n\
pub fn noting() / Note { note(1) }\n\
pub fn hiding() / Secret { secret(2) }\n";

#[test]
fn the_project_names_a_public_effect_of_a_dependency_with_a_path() {
    // ADR 0005: `handle util.Note` and the row `/ util.Note`.
    let pkg = scratch(
        "effect_path",
        &[
            ("weft.toml", MANIFEST),
            (
                "src/main.wf",
                "fn main() {\n    handle json.Note { fn note(x) {\n        print(x)\n        resume(())\n    } } in again()\n}\nfn again() / json.Note {\n    json.noting()\n    json.Note.note(3)\n}\n",
            ),
            ("deps/json/src/lib.wf", NOTE_LIB),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 0, "{}", out.text);
    let out = cmd(&["run", &pkg]);
    assert_eq!(out.code, 0, "{}", out.text);
    assert_eq!(out.text, "1\n3\n");
}

#[test]
fn the_hints_name_an_effect_of_a_dependency_as_the_project_writes_it() {
    let pkg = scratch(
        "effect_hints",
        &[
            ("weft.toml", MANIFEST),
            (
                "src/main.wf",
                "fn main() {\n    json.noting()\n}\nfn stated() / Note {\n    json.noting()\n}\nfn other() / par {\n    json.noting()\n}\n",
            ),
            ("deps/json/src/lib.wf", NOTE_LIB),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    for want in [
        "error[W0805]: `main` performs `json.Note`, and no handler handles it",
        "the runtime handles only the standard effects; handle `json.Note` in `main`",
        "error[W0101]: unknown effect `Note`",
        "the effect with this name is written `json.Note` here",
    ] {
        assert!(out.text.contains(want), "missing `{want}`:\n{}", out.text);
    }
    // The hint of W0702 in `other`, whose signature states another effect.
    // (The `ir` pipeline builds no IR for `stated`, whose signature names an
    // unknown effect: W0101 already rejects it. The old pipeline also gave
    // the hint there.)
    let want = "add `json.Note` to the effects after `/`, or handle it here";
    assert!(out.text.contains(want), "missing `{want}`:\n{}", out.text);
}

#[test]
fn the_project_cannot_name_a_private_effect_of_a_dependency() {
    let pkg = scratch(
        "private_effect",
        &[
            ("weft.toml", MANIFEST),
            (
                "src/main.wf",
                "fn main() {\n    handle json.Secret { fn secret(x) { resume(()) } } in json.hiding()\n}\nfn stated() / json.Secret { json.hiding() }\nfn direct() { json.Secret.secret(1) }\nfn other() / par { json.hiding() }\n",
            ),
            ("deps/json/src/lib.wf", NOTE_LIB),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    let private = out
        .text
        .lines()
        .filter(|l| l.starts_with("error[W0122]") && l.contains("is private"))
        .count();
    assert_eq!(private, 3, "{}", out.text);
    // The hints do not give a name that the project cannot write. The hint
    // is a note of W0702 in `other`, whose signature states another effect.
    // (The `ir` pipeline builds no IR for the functions with an error in
    // their signature or body, see
    // `the_hints_name_an_effect_of_a_dependency_as_the_project_writes_it`.)
    assert!(!out.text.contains("add `json.Secret`"), "{}", out.text);
    assert!(
        out.text
            .contains("`json.Secret` is private here: it, or a module around it, has no `pub`"),
        "{}",
        out.text
    );
}

#[test]
fn an_effect_whose_paths_a_nearer_module_hides_is_not_private() {
    // In module `x`, the path `a.Note` names `x.a`, not the module `a` of the
    // root. The effect is `pub` and in the same package, so the note must not
    // say that it is private.
    let dir = scratch(
        "hidden_effect",
        &[(
            "main.wf",
            "mod a {\n    pub effect Note { fn note(x: u64) }\n    pub fn f() / Note { note(1) }\n}\n\
             mod x {\n    pub mod a {\n        pub fn z() {}\n    }\n    pub fn kk() { b.call() }\n    pub fn kd() / Clock { b.call() }\n}\n\
             mod b {\n    pub fn call() / a.Note { a.f() }\n}\nfn main() {}\n",
        )],
    );
    let out = cmd(&["check", &format!("{dir}/main.wf")]);
    assert_eq!(out.code, 1, "{}", out.text);
    for want in [
        "error[W0701]: public function `kk` must state its effects: `/ main.a.Note`",
        "error[W0702]: `call` performs `main.a.Note`, which the signature does not allow",
        "`main.a.Note` has no name here: a nearer item hides the first name of each path to it",
    ] {
        assert!(out.text.contains(want), "missing `{want}`:\n{}", out.text);
    }
    assert!(!out.text.contains("is private"), "{}", out.text);
}

#[test]
fn a_dependency_cannot_have_the_name_main() {
    // The effects of the root have `main` in their identity (`main.Note`). The
    // effects of a dependency `main` would get the same identities, so the
    // handler of the root would handle them (QA5).
    let manifest = |name: &str| {
        format!("[package]\nname = \"app\"\nkind = \"lib\"\n\n[dependencies.{name}]\npath = \"deps/{name}\"\nauthority = []\n")
    };
    let lib = "pub effect Note { fn note(x: u64) }\npub fn noisy() / Note { note(1) }\n";
    let root = |name: &str| {
        format!("effect Note {{ fn note(x: u64) }}\npub fn quiet() / {name}.Note {{\n    handle Note {{ fn note(x) {{ resume(()) }} }} in {name}.noisy()\n}}\n")
    };
    let bad = scratch(
        "dep_named_main",
        &[
            ("weft.toml", &manifest("main")),
            ("src/lib.wf", &root("main")),
            ("deps/main/src/lib.wf", lib),
        ],
    );
    let out = cmd(&["check", &bad]);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("error[W0107]: a dependency cannot have the name `main`"),
        "{}",
        out.text
    );
    // With another name, the root states the effect of the dependency.
    let good = scratch(
        "dep_named_dep",
        &[
            ("weft.toml", &manifest("dep")),
            ("src/lib.wf", &root("dep")),
            ("deps/dep/src/lib.wf", lib),
        ],
    );
    let out = cmd(&["check", &good]);
    assert_eq!(out.code, 0, "{}", out.text);
}

/// Returns, for each task that `main` of the package at `pkg` spawns, true if
/// the scheduler may move it to another worker.
fn spawned_stealable(pkg: &str) -> Vec<bool> {
    let (_, c) = weft_cli::check_path(
        std::path::Path::new(pkg),
        weft_cli::package::Profile::default(),
    )
    .unwrap();
    assert!(c.ok(), "{:?}", c.codes());
    let opts = weft_interp::RunOptions {
        workers: 4,
        ..weft_interp::RunOptions::default()
    };
    let out = weft_interp::run_main(&c, &opts).unwrap();
    out.trace
        .iter()
        .filter_map(|e| match e {
            weft_interp::TraceEvent::Spawn { stealable, .. } => Some(*stealable),
            _ => None,
        })
        .collect()
}

#[test]
fn a_task_of_a_dependency_keeps_its_own_stealable_mark() {
    // The closure of the project and the closure of the dependency have the
    // same byte offsets in their files. The first task is stealable, the
    // second one captures an `Rc` and is pinned (ADR 0010).
    let main = "// a comment line!.\nfn main() / async, io {\n    scope { s => s.spawn(|| { let y = 123456789 }) }\n    json.bg()\n}\n";
    let lib = "pub fn bg() / async {\n    let r = Rc.new(0)\n    scope { s => s.spawn(|| { let y = r.clone() }) }\n}\n";
    let at = |src: &str, pat: &str| src.find(pat).unwrap();
    assert_eq!(at(main, "|| {"), at(lib, "|| {"));
    let manifest = "[package]\nname = \"app\"\n\n[dependencies.json]\npath = \"deps/json\"\nauthority = [\"async\"]\n";
    let pkg = scratch(
        "stealable_units",
        &[
            ("weft.toml", manifest),
            ("src/main.wf", main),
            ("deps/json/src/lib.wf", lib),
        ],
    );
    assert_eq!(spawned_stealable(&pkg), vec![true, false]);
}

/// Runs `weft COMMAND` on a project that uses dependency `c` with source `lib` and
/// grants it `authority` (the text of the TOML list).
fn with_foreign(name: &str, command: &str, authority: &str, lib: &str) -> weft_cli::Output {
    let manifest = format!(
        "[package]\nname = \"app\"\n\n[dependencies.c]\npath = \"deps/c\"\nauthority = {authority}\n"
    );
    let pkg = scratch(
        name,
        &[
            ("weft.toml", &manifest),
            (
                "src/main.wf",
                "fn main() / io {\n    print(c.go(\"s\"))\n}\n",
            ),
            ("deps/c/src/lib.wf", lib),
        ],
    );
    cmd(&[command, &pkg])
}

/// A foreign function that states less than it could do. No tool can check its row.
const FOREIGN: &str = "extern fn send(s: String) -> u64 / log\n\
pub fn go(s: String) -> u64 / log { send(s) }\n";

const NEEDS_FOREIGN: &str = "error[W0901]: dependency `c` declares the foreign function `send`, \
but the project does not grant `foreign` to `c`";

#[test]
fn a_foreign_function_of_a_dependency_needs_the_foreign_grant() {
    for command in ["check", "deps", "run", "test"] {
        let name = format!("foreign_no_grant_{command}");
        let out = with_foreign(&name, command, "[\"log\"]", FOREIGN);
        let text = format!("{}{}", out.text, out.stderr);
        assert_eq!(out.code, 1, "{command}: {text}");
        assert_eq!(text.matches(NEEDS_FOREIGN).count(), 1, "{command}: {text}");
        assert!(
            text.contains(
                "add `foreign` to `authority` of [dependencies.c] in weft.toml only if you trust \
                 this code with everything"
            ),
            "{command}: {text}"
        );
    }
}

#[test]
fn the_foreign_grant_permits_a_foreign_function() {
    for command in ["check", "deps"] {
        let name = format!("foreign_grant_{command}");
        let out = with_foreign(&name, command, "[\"log\", \"foreign\"]", FOREIGN);
        assert_eq!(out.code, 0, "{command}: {}", out.text);
    }
}

/// Each standard effect together, `io`, is not the foreign grant.
#[test]
fn no_effect_grant_implies_the_foreign_grant() {
    let all = "[\"io\", \"fail\", \"par\"]";
    let out = with_foreign("foreign_io", "check", all, FOREIGN);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(out.text.contains(NEEDS_FOREIGN), "{}", out.text);
}

/// The foreign grant does not grant the effects that the code states.
#[test]
fn the_foreign_grant_implies_no_effect_grant() {
    let out = with_foreign("foreign_only", "check", "[\"foreign\"]", FOREIGN);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(!out.text.contains(NEEDS_FOREIGN), "{}", out.text);
    assert!(
        out.text
            .contains("error[W0901]: dependency `c` function `go` needs `log`"),
        "{}",
        out.text
    );
}

/// A foreign function counts where it is: in a nested module, and when no code
/// calls it.
#[test]
fn a_foreign_function_in_a_module_of_a_dependency_needs_the_grant() {
    let lib = "mod sys { extern fn send(s: String) / log }\n\
pub fn go(s: String) -> u64 { 1 }\n";
    let out = with_foreign("foreign_module", "check", "[\"log\"]", lib);
    assert_eq!(out.code, 1, "{}", out.text);
    assert!(
        out.text
            .contains("dependency `c` declares the foreign function `send`"),
        "{}",
        out.text
    );
}

/// The project itself needs no grant: the user wrote or accepted that code.
#[test]
fn the_project_can_declare_a_foreign_function() {
    let pkg = scratch(
        "foreign_root",
        &[
            ("weft.toml", MANIFEST),
            (
                "src/main.wf",
                "extern fn send(s: String) / log\nfn main() / io {\n    send(\"s\")\n}\n",
            ),
            ("deps/json/src/lib.wf", LIB),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 0, "{}", out.text);
}

#[test]
fn a_private_name_gives_one_error_with_a_way_out() {
    // Review of ADR 0027, stage F1.
    let dir = scratch(
        "private_hints",
        &[(
            "main.wf",
            "mod t {\n    pub struct D { y: i64, pub m: i64 }\n    struct Raw { n: i64 }\n    mod hid {\n        fn h() -> i64 { 1 }\n        pub effect Vis { fn vv() }\n        pub fn go() / Vis { vv() }\n    }\n    pub fn vis() / hid.Vis { hid.go() }\n    effect Priv { fn pp() }\n}\n\
fn row(d: &t.D) / mut(d.y) {}\n\
fn one() { let r = t.Raw(1) }\n\
fn two() { t.hid.h() }\n\
fn few() { let d = t.D(1) }\n\
fn eff() / log { t.vis() }\n\
fn unknown() / Priv {}\nfn main() {}\n",
        )],
    );
    let out = cmd(&["check", &format!("{dir}/main.wf")]);
    let errors: Vec<&str> = out
        .text
        .lines()
        .filter(|l| l.starts_with("error"))
        .collect();
    let want = [
        "error[W0122]: field `y` of `D` is private to module `t`",
        "error[W0122]: `Raw` is private to module `t`",
        "error[W0122]: `hid` is private to module `t`",
        "error[W0122]: cannot make `D` here: its field `y` is private to module `t`",
        "error[W0101]: unknown effect `Priv`",
    ];
    for w in want {
        assert_eq!(
            errors.iter().filter(|l| **l == w).count(),
            1,
            "`{w}`:\n{}",
            out.text
        );
    }
    // The five errors, and the W0702 of `eff`.
    assert_eq!(errors.len(), 6, "{}", out.text);
    for w in [
        "a signature can name the part around it: `mut(d)`, or `in d..` for a reference",
        "`main.t.hid.Vis` is private here: it, or a module around it, has no `pub`",
        "`main.t.Priv` is private here",
    ] {
        assert!(out.text.contains(w), "missing `{w}`:\n{}", out.text);
    }
}

/// The library of the tests of exported places.
const BANK: &str = "pub struct Acct {\n    hits: u64,\n    log: Vec<u64>,\n    spare: u64,\n    pub place counter = hits,\n    pub place entries = log[],\n}\n\
pub fn acct() -> Acct { Acct(0, [1], 0) }\n\
impl Acct {\n    pub fn hit(self) / mut(self.counter) { self.hits += 1 }\n    pub fn first(self) -> &u64 in self.entries { &self.log[0] }\n    pub fn grow(self) / mut(self) { self.log.push(1) }\n    pub fn save(self) / mut(self) { self.spare = 1 }\n}\n";

#[test]
fn the_project_uses_the_exported_places_of_a_dependency() {
    let main = "fn both(a: &json.Acct) / mut(a.counter) {\n    let r = a.first()\n    a.hit()\n    print(r)\n}\nfn main() {\n    let a = json.acct()\n    both(&a)\n}\n";
    let pkg = scratch(
        "exported_places",
        &[
            ("weft.toml", MANIFEST),
            ("src/main.wf", main),
            ("deps/json/src/lib.wf", BANK),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 0, "{}", out.text);
}

#[test]
fn a_message_outside_a_module_has_no_private_field() {
    // W0301 and W0703 show the exported name, and W0701 proposes it.
    let main = "fn late(a: &json.Acct) / mut(a) {\n    let r = a.first()\n    a.grow()\n    print(r)\n}\nfn none(a: &json.Acct) / mut() { a.hit() }\npub fn unstated(a: &json.Acct) { a.hit() }\nfn main() {}\n";
    let main = main.replace(" / mut() ", " / io ");
    let pkg = scratch(
        "exported_messages",
        &[
            ("weft.toml", MANIFEST),
            ("src/main.wf", &main),
            ("deps/json/src/lib.wf", BANK),
        ],
    );
    let out = cmd(&["check", "--explain", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    for want in [
        "r : &u64 in a.entries ",
        "error[W0703]: `hit` mutates `a.counter`, which the signature does not allow",
        "add `mut(a.counter)` to the effects after `/`",
        "error[W0701]: public function `unstated` must state its effects: `/ mut(a.counter)`",
    ] {
        assert!(out.text.contains(want), "missing `{want}`:\n{}", out.text);
    }
    for private in ["a.hits", "a.log", "a.spare"] {
        assert!(
            !out.text.contains(private),
            "has `{private}`:\n{}",
            out.text
        );
    }
}

#[test]
fn a_public_signature_of_a_library_names_only_what_other_packages_see() {
    // The same text is a library (`src/lib.wf`): its callers are outside.
    let lib = "pub struct S { n: u64, pub m: u64 }\n\
pub fn bad(s: &S) / mut(s.n) { s.n = 1 }\n\
pub fn good(s: &S) / mut(s.m) { s.m = 1 }\n\
fn private(s: &S) / mut(s.n) { s.n = 1 }\n";
    let pkg = scratch(
        "public_signature",
        &[
            ("weft.toml", "[package]\nname = \"lib\"\nkind = \"lib\"\n"),
            ("src/lib.wf", lib),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 1, "{}", out.text);
    let want = "error[W0122]: the place `s.n` of a `pub` function goes through a private field of `S`, which its callers cannot name";
    assert!(out.text.contains(want), "{}", out.text);
    let errors = out.text.lines().filter(|l| l.starts_with("error")).count();
    assert_eq!(errors, 1, "{}", out.text);

    // In a binary, each caller is in the root module, which sees the field.
    let pkg = scratch(
        "public_signature_of_a_binary",
        &[
            ("weft.toml", "[package]\nname = \"bin\"\n"),
            ("src/main.wf", &format!("{lib}fn main() {{}}\n")),
        ],
    );
    let out = cmd(&["check", &pkg]);
    assert_eq!(out.code, 0, "{}", out.text);
}
