//! `cargo xtask check-copies`: the link crate uses the definitions of the
//! developments that it links.
//!
//! The link crate (`proofs/link`) includes the source files with
//! `#[path = ...]`. It does not copy them. The check fails if:
//!
//! 1. `src/lib.rs` and `src/effects/mod.rs` do not include exactly the files of
//!    `proofs/link/INCLUDES`, an include has a form that the check cannot read,
//!    an included file does not exist, or its home crate does not declare it as
//!    a module (then the link would use a file that its home does not verify).
//!    A declaration under a `#[cfg ...]` attribute does not count;
//! 2. an own file of the link crate defines an item with the name of an item of
//!    an included file, at any indentation and with any visibility (a shadow
//!    copy can drift from its source);
//! 3. a verbatim copy differs from its source. A verbatim copy is a block
//!    between the lines `// COPY OF <path from proofs/link>: <item>` and
//!    `// END COPY`. The block must be identical to the item in that file.

use std::collections::BTreeSet;
use std::path::Path;

use smop::prelude::*;

use crate::text;

/// The files that hold the includes, and the directory (relative to `src/`)
/// to which the paths of each one are relative.
const INCLUDERS: &[(&str, &str)] = &[("lib.rs", "."), ("effects/mod.rs", "effects")];

/// The start of an item: any indentation, any visibility, the Verus modes.
const ITEM: &str = r"^\s*(pub(\([^)]*\))?\s+)?((open|closed|uninterp)\s+)?(broadcast\s+)?((spec|proof|exec)(\([a-z]+\))?\s+)?(const\s+)?(fn|struct|enum|type|trait|const|static|union)\s+";

/// The result of the check.
#[derive(Debug, Default)]
pub struct Report {
    /// The failures, each one a `FAIL: ...` text (it can have more lines).
    pub failures: Vec<String>,
    /// The number of included source files.
    pub included: usize,
    /// The number of verbatim copies.
    pub copies: usize,
}

impl Report {
    /// The last line of a check with no failure.
    pub fn summary(&self) -> String {
        format!(
            "check-copies: {} included source files, no shadow copies, {} verbatim copies identical",
            self.included, self.copies
        )
    }
}

/// Runs the check on `proofs/link` of `root` and prints the result.
pub fn run(root: &Path) -> Result<()> {
    let report = check(&root.join("proofs/link"))?;
    finish(&report)
}

/// Prints the report. A failure is an error.
pub fn finish(report: &Report) -> Result<()> {
    for f in &report.failures {
        println!("{f}");
    }
    ensure!(
        report.failures.is_empty(),
        "check-copies: {} failures",
        report.failures.len()
    );
    println!("{}", report.summary());
    Ok(())
}

/// Checks the link crate in `link` (a copy of `proofs/link` with the crates
/// that it includes at the same relative paths).
pub fn check(link: &Path) -> Result<Report> {
    let mut report = Report::default();
    let expected = text::list_lines(&fs::read_string(link.join("INCLUDES"))?);
    let included = check_includes(link, &expected, &mut report)?;
    if included.is_empty() {
        report
            .failures
            .push("FAIL: src/lib.rs includes no source file".to_owned());
        return Ok(report);
    }
    report.included = included.len();
    let own = own_files(link)?;
    check_shadows(link, &included, &own, &mut report)?;
    check_verbatim(link, &own, &mut report)?;
    Ok(report)
}

/// Check 1. Gives the included files, as paths relative to `link`.
fn check_includes(link: &Path, expected: &[String], report: &mut Report) -> Result<Vec<String>> {
    let any_path = re::compile(r"^\s*#!?\[\s*path")?;
    let path_attr = re::compile(r#"^\s*#\[\s*path\s*=\s*"([^"]+)"\s*\]\s*$"#)?;
    let mut raw = 0;
    let mut rels = Vec::new();
    for (file, base) in INCLUDERS {
        let src = fs::read_string(link.join("src").join(file))?;
        for line in src.lines() {
            if any_path.is_match(line) {
                raw += 1;
            }
            if let Some(c) = path_attr.captures(line) {
                let rel = text::normalize(&Path::new(base).join(&c[1]));
                rels.push(text::slash(&rel));
            }
        }
    }
    if rels.len() != raw {
        report.failures.push(format!(
            "FAIL: the include files have {raw} path attributes, but only {} have the form #[path = \"...\"] on a line of their own",
            rels.len()
        ));
    }
    let mut want = expected.to_vec();
    want.sort();
    let mut got = rels.clone();
    got.sort();
    if want != got {
        let mut msg =
            "FAIL: the includes of src/lib.rs and src/effects/mod.rs are not the expected files:"
                .to_owned();
        for line in text::sorted_diff(&want, &got) {
            msg.push_str("\n    ");
            msg.push_str(&line);
        }
        report.failures.push(msg);
    }
    let mut included = Vec::new();
    for rel in rels {
        let file = format!("src/{rel}");
        if !link.join(&file).is_file() {
            report
                .failures
                .push(format!("FAIL: included file {file} does not exist"));
            continue;
        }
        let parent = file.rsplit_once('/').map_or(".", |(dir, _)| dir);
        let home = format!("{parent}/lib.rs");
        let stem = rel
            .rsplit('/')
            .next()
            .unwrap_or(&rel)
            .trim_end_matches(".rs")
            .to_owned();
        let declared = match fs::read_string(link.join(&home)) {
            Ok(src) => declares_module(&src, &stem)?,
            Err(_) => false,
        };
        if !declared {
            report.failures.push(format!(
                "FAIL: {home} does not declare 'pub mod {stem};' without a cfg attribute"
            ));
        }
        included.push(file);
    }
    Ok(included)
}

/// Whether `src` declares `pub mod STEM;` at column 0, with no `cfg` in the
/// attribute lines and doc comments directly above it.
fn declares_module(src: &str, stem: &str) -> Result<bool> {
    let attr = re::compile(r"^\s*(#\[|///)")?;
    let decl = format!("pub mod {stem};");
    let mut attrs = String::new();
    let mut ok = false;
    for line in src.lines() {
        if attr.is_match(line) {
            attrs.push_str(line);
            attrs.push('\n');
            continue;
        }
        if line.starts_with(&decl) && !attrs.contains("cfg") {
            ok = true;
        }
        attrs.clear();
    }
    Ok(ok)
}

/// The `.rs` files of `link/src`, as paths relative to `link`, sorted.
fn own_files(link: &Path) -> Result<Vec<String>> {
    text::files_below(link, &["src"], ".rs")
}

/// The names of the items that `src` defines.
fn item_names(src: &str, names: &mut BTreeSet<String>) -> Result<()> {
    let item = re::compile(&format!("{ITEM}(?P<name>[A-Za-z_][A-Za-z0-9_]*)"))?;
    for line in src.lines() {
        if let Some(c) = item.captures(line) {
            names.insert(c["name"].to_owned());
        }
    }
    Ok(())
}

/// Check 2: no shadow copies. An item in a marked copy block is not a shadow
/// copy: check 3 compares it with its source.
fn check_shadows(
    link: &Path,
    included: &[String],
    own: &[String],
    report: &mut Report,
) -> Result<()> {
    let marker = re::compile(r"^// COPY OF [^:]+: ([A-Za-z_][A-Za-z0-9_]*)$")?;
    let mut theirs = BTreeSet::new();
    for f in included {
        item_names(&fs::read_string(link.join(f))?, &mut theirs)?;
    }
    let mut mine = BTreeSet::new();
    let mut marked = BTreeSet::new();
    for f in own {
        let src = fs::read_string(link.join(f))?;
        item_names(&src, &mut mine)?;
        for line in src.lines() {
            if let Some(c) = marker.captures(line) {
                marked.insert(c[1].to_owned());
            }
        }
    }
    let dups: Vec<&String> = theirs
        .intersection(&mine)
        .filter(|n| !marked.contains(*n))
        .collect();
    if !dups.is_empty() {
        let mut msg =
            "FAIL: the link crate defines items that an included file defines:".to_owned();
        for d in dups {
            msg.push_str("\n    ");
            msg.push_str(d);
        }
        report.failures.push(msg);
    }
    Ok(())
}

/// A verbatim copy block of an own file.
#[derive(Debug, PartialEq, Eq)]
struct Block {
    /// The source file, relative to the link crate.
    src: String,
    /// The name of the item.
    item: String,
    /// The lines of the block.
    lines: Vec<String>,
}

/// The copy blocks of `src`.
fn blocks(src: &str) -> Vec<Block> {
    let mut out: Vec<Block> = Vec::new();
    let mut open = false;
    for line in src.lines() {
        if let Some(head) = line.strip_prefix("// COPY OF ") {
            let (file, item) = head.split_once(": ").unwrap_or((head, head));
            out.push(Block {
                src: file.to_owned(),
                item: item.to_owned(),
                lines: Vec::new(),
            });
            open = true;
        } else if line.starts_with("// END COPY") {
            open = false;
        } else if open {
            if let Some(b) = out.last_mut() {
                b.lines.push(line.to_owned());
            }
        }
    }
    out
}

/// The text of item `name` in `src`: its doc comments and attributes, then
/// the item up to a closing brace in column 0 (or a line that ends with `;`).
fn extract_item(src: &str, name: &str) -> Result<Vec<String>> {
    let pat = re::compile(&format!(
        "{ITEM}{}([^A-Za-z0-9_]|$)",
        smop::re::escape(name)
    ))?;
    let ends = re::compile(r";\s*$")?;
    let mut buf: Vec<String> = Vec::new();
    let mut out = Vec::new();
    let mut found = false;
    for line in src.lines() {
        if found {
            out.push(line.to_owned());
            if line == "}" {
                break;
            }
            continue;
        }
        if line.starts_with("///") || line.starts_with("#[") {
            buf.push(line.to_owned());
            continue;
        }
        if pat.is_match(line) {
            found = true;
            out.append(&mut buf);
            out.push(line.to_owned());
            if ends.is_match(line) {
                break;
            }
            continue;
        }
        buf.clear();
    }
    Ok(out)
}

/// Check 3: verbatim copies.
fn check_verbatim(link: &Path, own: &[String], report: &mut Report) -> Result<()> {
    for f in own {
        for block in blocks(&fs::read_string(link.join(f))?) {
            report.copies += 1;
            let src = link.join(&block.src);
            if !src.is_file() {
                report.failures.push(format!(
                    "FAIL: {f}: copy of {} names a missing file {}",
                    block.item, block.src
                ));
                continue;
            }
            let want = extract_item(&fs::read_string(&src)?, &block.item)?;
            if want != block.lines {
                let mut msg = format!(
                    "FAIL: {f}: the copy of {} differs from {}:",
                    block.item, block.src
                );
                for line in text::line_diff(&want.join("\n"), &block.lines.join("\n"), 40) {
                    msg.push_str("\n    ");
                    msg.push_str(&line);
                }
                report.failures.push(msg);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small tree with the layout of the repository: `proofs/link` and a
    /// crate that it includes.
    fn tree(lib: &str, own: &str, includes: &str) -> Result<fs::TempDir> {
        let dir = fs::temp_dir()?;
        let root = dir.path();
        fs::write_with_parents(
            root.join("crates/core/src/lib.rs"),
            "/// Docs.\npub mod places;\n#[cfg(test)]\npub mod tested;\n",
        )?;
        fs::write_with_parents(
            root.join("crates/core/src/places.rs"),
            "/// A place.\npub struct Place {\n    x: u8,\n}\n\npub spec fn deep(p: Place) -> bool;\nfn helper() {}\n",
        )?;
        fs::write_with_parents(root.join("crates/core/src/tested.rs"), "fn t() {}\n")?;
        fs::write_with_parents(root.join("proofs/link/src/lib.rs"), lib)?;
        fs::write_with_parents(root.join("proofs/link/src/effects/mod.rs"), "")?;
        fs::write_with_parents(root.join("proofs/link/src/own.rs"), own)?;
        fs::write_with_parents(root.join("proofs/link/INCLUDES"), includes)?;
        Ok(dir)
    }

    const LIB: &str = "#[path = \"../../../crates/core/src/places.rs\"]\npub mod places;\n";
    const INCLUDES: &str = "# comment\n../../../crates/core/src/places.rs\n";

    #[test]
    fn a_clean_link_passes() -> Result<()> {
        let dir = tree(LIB, "fn mine() {}\n", INCLUDES)?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert!(r.failures.is_empty(), "{:?}", r.failures);
        assert_eq!((r.included, r.copies), (1, 0));
        assert!(r.summary().contains("1 included source files"));
        finish(&r)
    }

    #[test]
    fn an_include_that_is_not_listed_fails() -> Result<()> {
        let dir = tree(LIB, "", "../../../crates/core/src/other.rs\n")?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert_eq!(r.failures.len(), 1, "{:?}", r.failures);
        assert!(r.failures[0].contains("-../../../crates/core/src/other.rs"));
        assert!(r.failures[0].contains("+../../../crates/core/src/places.rs"));
        assert!(finish(&r).is_err());
        Ok(())
    }

    #[test]
    fn an_include_of_another_form_fails() -> Result<()> {
        let lib = format!("{LIB}#[path=\"x.rs\"] pub mod x;\n");
        let dir = tree(&lib, "", INCLUDES)?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert!(r.failures[0].contains("2 path attributes, but only 1"));
        Ok(())
    }

    #[test]
    fn a_missing_file_and_a_cfg_module_fail() -> Result<()> {
        let lib = "#[path = \"../../../crates/core/src/gone.rs\"]\nmod a;\n#[path = \"../../../crates/core/src/tested.rs\"]\nmod b;\n";
        let inc = "../../../crates/core/src/gone.rs\n../../../crates/core/src/tested.rs\n";
        let dir = tree(lib, "", inc)?;
        let r = check(&dir.path().join("proofs/link"))?;
        let all = r.failures.join("\n");
        assert!(all.contains("included file src/../../../crates/core/src/gone.rs does not exist"));
        assert!(all.contains("does not declare 'pub mod tested;' without a cfg attribute"));
        Ok(())
    }

    #[test]
    fn no_include_is_a_failure() -> Result<()> {
        let dir = tree("", "", "")?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert_eq!(r.failures, vec!["FAIL: src/lib.rs includes no source file"]);
        Ok(())
    }

    #[test]
    fn a_shadow_copy_fails() -> Result<()> {
        let dir = tree(
            LIB,
            "    pub(crate) open spec fn deep(p: u8) -> bool { true }\n",
            INCLUDES,
        )?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert_eq!(r.failures.len(), 1);
        assert!(r.failures[0].ends_with("\n    deep"), "{}", r.failures[0]);
        Ok(())
    }

    #[test]
    fn a_verbatim_copy_must_match() -> Result<()> {
        let good = "// COPY OF ../../crates/core/src/places.rs: Place\n/// A place.\npub struct Place {\n    x: u8,\n}\n// END COPY\n";
        let dir = tree(LIB, good, INCLUDES)?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert!(r.failures.is_empty(), "{:?}", r.failures);
        assert_eq!(r.copies, 1);

        let bad = good.replace("x: u8", "x: u16");
        let dir = tree(LIB, &bad, INCLUDES)?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert!(
            r.failures[0].contains("the copy of Place differs"),
            "{:?}",
            r.failures
        );
        assert!(r.failures[0].contains("x: u16"));

        let gone = good.replace("places.rs: Place", "nothing.rs: Place");
        let dir = tree(LIB, &gone, INCLUDES)?;
        let r = check(&dir.path().join("proofs/link"))?;
        assert!(r.failures[0].contains("names a missing file"));
        Ok(())
    }

    #[test]
    fn extract_item_takes_docs_and_stops_at_the_end() -> Result<()> {
        let src = "// x\n/// Doc.\n#[verifier::opaque]\npub open spec fn f(a: u8) -> u8 {\n    a\n}\nfn g() {}\n";
        assert_eq!(
            extract_item(src, "f")?,
            vec![
                "/// Doc.",
                "#[verifier::opaque]",
                "pub open spec fn f(a: u8) -> u8 {",
                "    a",
                "}"
            ]
        );
        assert_eq!(
            extract_item("pub spec fn h(x: u8) -> bool;\nfn k() {}\n", "h")?.len(),
            1
        );
        assert!(extract_item("fn ff() {}\n", "f")?.is_empty());
        Ok(())
    }

    #[test]
    fn item_names_read_the_verus_modes() -> Result<()> {
        let mut n = BTreeSet::new();
        item_names(
            "pub broadcast proof fn a() {}\n  pub(crate) closed spec fn b() {}\nconst C: u8 = 1;\npub const fn d() {}\nexec(checked) fn e() {}\n// fn f() {}\n",
            &mut n,
        )?;
        assert_eq!(
            n.into_iter().collect::<Vec<_>>(),
            vec!["C", "a", "b", "d", "e"]
        );
        Ok(())
    }

    #[test]
    fn declares_module_ignores_cfg_and_indentation() -> Result<()> {
        assert!(declares_module("/// a\npub mod m;\n", "m")?);
        assert!(!declares_module("#[cfg(x)]\npub mod m;\n", "m")?);
        assert!(!declares_module("    pub mod m;\n", "m")?);
        assert!(declares_module("#[cfg(x)]\nfn y() {}\npub mod m;\n", "m")?);
        Ok(())
    }
}
