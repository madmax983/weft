//! `cargo xtask lean-syntax`: `proofs/lean/Weft/IR/Syntax.lean` copies the IR
//! types of `crates/weft-ir`.
//!
//! For each `inductive` of the Lean file, the Rust enum of the same name must
//! have the same variants in the same order. For each `structure`, the Rust
//! struct of the same name must have the same fields in the same order
//! (without `origin`, which the JSON form does not hold). The Lean-only
//! structures `Tys` and `Doc` are the views of `crates/weft-ir/src/json.rs`.

use std::collections::HashMap;
use std::path::Path;

use smop::prelude::*;

use crate::text;

/// The structures that only the Lean file has.
const LEAN_ONLY: [&str; 2] = ["Tys", "Doc"];

/// The enums and structs of the Rust IR: name to variants or fields.
#[derive(Debug, Default)]
pub struct RustTypes {
    enums: HashMap<String, Vec<String>>,
    structs: HashMap<String, Vec<String>>,
}

impl RustTypes {
    /// Reads the types of one Rust file. A later file wins for a name that
    /// two files define.
    pub fn read(&mut self, src: &str) -> Result<()> {
        let enum_re = re::compile(r"(?s)pub enum (\w+) \{(.*?)\n\}")?;
        let variant = re::compile(r"(?m)^    ([A-Z]\w*)\b")?;
        let struct_re = re::compile(r"(?s)pub struct (\w+) \{(.*?)\n\}")?;
        let field = re::compile(r"(?m)^    (?:pub )?(\w+):")?;
        for c in enum_re.captures_iter(src) {
            let vs = variant
                .captures_iter(&c[2])
                .map(|v| v[1].to_owned())
                .collect();
            self.enums.insert(c[1].to_owned(), vs);
        }
        for c in struct_re.captures_iter(src) {
            let fs = field
                .captures_iter(&c[2])
                .map(|f| f[1].to_owned())
                .filter(|f| f != "origin")
                .collect();
            self.structs.insert(c[1].to_owned(), fs);
        }
        Ok(())
    }
}

/// Compares the Lean file with the Rust types. Gives the number of Lean
/// types, or the differences.
pub fn compare(lean: &str, rust: &RustTypes) -> Result<std::result::Result<usize, Vec<String>>> {
    let inductive = re::compile(r"(?s)inductive (\w+) where\n(.*?)\n  deriving")?;
    let ctor = re::compile(r"\|\s*([A-Z]\w*)")?;
    let structure = re::compile(r"(?s)structure (\w+) where\n(.*?)\n  deriving")?;
    let field = re::compile(r"(?m)^  («?\w+»?) :")?;
    let mut bad = Vec::new();
    let mut n = 0;
    for c in inductive.captures_iter(lean) {
        n += 1;
        let name = &c[1];
        let got: Vec<String> = ctor.captures_iter(&c[2]).map(|m| m[1].to_owned()).collect();
        match rust.enums.get(name) {
            None => bad.push(format!("{name}: no Rust enum")),
            Some(want) if *want != got => bad.push(format!("{name}: Rust {want:?}, Lean {got:?}")),
            Some(_) => {}
        }
    }
    for c in structure.captures_iter(lean) {
        n += 1;
        let name = &c[1];
        if LEAN_ONLY.contains(&name) {
            continue;
        }
        let got: Vec<String> = field
            .captures_iter(&c[2])
            .map(|m| m[1].trim_matches(['«', '»']).to_owned())
            .collect();
        match rust.structs.get(name) {
            None => bad.push(format!("{name}: no Rust struct")),
            Some(want) if *want != got => bad.push(format!("{name}: Rust {want:?}, Lean {got:?}")),
            Some(_) => {}
        }
    }
    Ok(if bad.is_empty() { Ok(n) } else { Err(bad) })
}

/// Runs the check on the repository at `root`.
pub fn run(root: &Path) -> Result<()> {
    let mut rust = RustTypes::default();
    for f in text::files_below(root, &["crates/weft-ir/src"], ".rs")? {
        // Only the files directly in src/, as `glob("src/*.rs")`.
        if f.matches('/').count() == 3 {
            rust.read(&fs::read_string(root.join(f))?)?;
        }
    }
    let lean = fs::read_string(root.join("proofs/lean/Weft/IR/Syntax.lean"))?;
    match compare(&lean, &rust)? {
        Ok(n) => {
            println!("{n} Lean types agree with crates/weft-ir");
            Ok(())
        }
        Err(bad) => bail!(
            "Weft/IR/Syntax.lean differs from crates/weft-ir:\n{}",
            bad.join("\n")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RUST: &str = "pub enum Op {\n    Add,\n    Sub(u8),\n    // a comment\n}\n\npub struct Body {\n    pub locals: u32,\n    origin: Span,\n    blocks: Vec<u8>,\n}\n";

    fn rust() -> Result<RustTypes> {
        let mut r = RustTypes::default();
        r.read(RUST)?;
        Ok(r)
    }

    #[test]
    fn matching_types_agree() -> Result<()> {
        let lean = "inductive Op where\n  | Add\n  | Sub (x : Nat)\n  deriving Repr\n\nstructure Body where\n  locals : Nat\n  «blocks» : List Nat\n  deriving Repr\n\nstructure Tys where\n  x : Nat\n  deriving Repr\n";
        assert_eq!(compare(lean, &rust()?)?, Ok(3));
        Ok(())
    }

    #[test]
    fn differences_are_named() -> Result<()> {
        let lean = "inductive Op where\n  | Sub\n  | Add\n  deriving Repr\ninductive Ty where\n  | A\n  deriving Repr\nstructure Body where\n  locals : Nat\n  deriving Repr\nstructure Gone where\n  x : Nat\n  deriving Repr\n";
        let bad = compare(lean, &rust()?)?.err().context("no difference")?;
        assert_eq!(
            bad,
            vec![
                "Op: Rust [\"Add\", \"Sub\"], Lean [\"Sub\", \"Add\"]",
                "Ty: no Rust enum",
                "Body: Rust [\"locals\", \"blocks\"], Lean [\"locals\"]",
                "Gone: no Rust struct",
            ]
        );
        Ok(())
    }

    #[test]
    fn the_repository_agrees() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        run(&root)
    }
}
