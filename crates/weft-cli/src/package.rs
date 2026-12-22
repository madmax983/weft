//! Packages: `weft.toml`, dependencies and their authority.
//!
//! A project grants each dependency a set of standard effects. The code of
//! the dependency must stay inside that set. This applies to the row of each
//! function, also a private one: the root can call only a `pub` function
//! (W0101), but a public function or a returned closure can run a private
//! one. It also applies to the effects that its body infers beyond its
//! signature. It also applies to each effect that a closure
//! in a body performs, because the closure can leave the dependency as a
//! value. Only the standard effects count. A user effect of a dependency
//! needs no authority, because the caller must handle it. When the project
//! loads a JSON parser that asks for `Net`, W0901 rejects it ("install
//! time").
//!
//! The row of an `extern fn` is a claim that nothing can check. So a
//! dependency that declares one needs the grant `foreign` too ([`FOREIGN`]).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use weft_syntax::diag::Code;

use anyhow::{bail, Context, Result};
use serde::Deserialize;
use weft_sema::{effects, Analysis, Unit};
use weft_syntax::ast::{Item, ItemKind, ModDecl, ModOrigin, Span};
use weft_syntax::diag::{Diagnostic, ROOT_UNIT};
use weft_syntax::{parse_file_in, SourceFile, UnitIds};

/// The word in `authority` that lets a dependency declare an `extern fn`. It is
/// not an effect: foreign code can do more than its row states, so this grant
/// means "trust this code with everything". No effect implies it, also not `io`.
const FOREIGN: &str = "foreign";

/// The kind of package.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    /// A binary: it may install root handlers and enable the GC tier.
    #[default]
    Bin,
    /// A library.
    Lib,
}

/// The runtime profile.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Runtime {
    /// `std.rt` handles the standard effects.
    #[default]
    Std,
    /// The embedded profile: `main` installs its own executor.
    None,
}

/// The `[package]` table.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageTable {
    /// The package name.
    pub name: String,
    /// The package kind.
    #[serde(default)]
    pub kind: Kind,
    /// The GC tier switch (Phase 3). Only a binary may set it.
    #[serde(default)]
    pub gc: bool,
    /// The runtime profile.
    #[serde(default)]
    pub runtime: Runtime,
}

/// A `[dependencies.NAME]` table.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DepTable {
    /// The path of the dependency, relative to the manifest.
    pub path: String,
    /// The effects that the project grants to the dependency, and `foreign` if
    /// the dependency can declare foreign functions.
    #[serde(default)]
    pub authority: Vec<String>,
}

/// A parsed `weft.toml`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    /// The package table.
    pub package: PackageTable,
    /// The dependencies by name.
    #[serde(default)]
    pub dependencies: std::collections::BTreeMap<String, DepTable>,
}

impl Manifest {
    /// Reads a manifest.
    pub fn read(path: &Path) -> Result<Self> {
        let text =
            fs::read_to_string(path).with_context(|| format!("cannot read {}", path.display()))?;
        toml::from_str(&text).with_context(|| format!("{} is not a valid manifest", path.display()))
    }
}

/// A dependency as loaded.
#[derive(Clone, Debug)]
pub struct Dependency {
    /// The module name.
    pub name: String,
    /// The unit index.
    pub unit: usize,
    /// The granted effects, canonical and closed under implication.
    pub authority: BTreeSet<String>,
    /// The project grants `foreign`: the dependency can declare an `extern fn`.
    pub foreign: bool,
    /// The grants as written.
    pub written: Vec<String>,
    /// The dependency's own manifest. A dependency with no `weft.toml` is a
    /// plain library.
    pub manifest: Option<Manifest>,
}

/// A loaded program: a file or a package directory.
#[derive(Clone, Debug)]
pub struct Package {
    /// The source of each unit: the prelude
    /// ([`PRELUDE_UNIT`](weft_syntax::diag::PRELUDE_UNIT)), the root
    /// ([`ROOT_UNIT`]), then the dependencies.
    pub files: Vec<SourceFile>,
    /// The parsed units.
    pub units: Vec<Unit>,
    /// The root manifest, for a package.
    pub manifest: Option<Manifest>,
    /// The dependencies.
    pub deps: Vec<Dependency>,
}

/// The profile that the flags choose. `None` keeps the value of the manifest
/// or of the file markers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Profile {
    /// `--lib` (true) or `--bin` (false).
    pub library: Option<bool>,
    /// `--no-runtime` (true) or `--runtime` (false).
    pub no_runtime: Option<bool>,
}

impl Package {
    /// Returns the analysis options of the root. A package takes them from its
    /// manifest, a single file from its file markers (`// weft: library`). The
    /// flags win over both.
    pub fn options(&self, flags: Profile) -> weft_sema::Options {
        let own = match &self.manifest {
            Some(m) => weft_sema::Options {
                library: m.package.kind == Kind::Lib,
                no_runtime: m.package.runtime == Runtime::None,
                ..weft_sema::Options::default()
            },
            None => self
                .files
                .get(ROOT_UNIT)
                .map_or_else(weft_sema::Options::default, |f| {
                    weft_sema::Options::from_markers(f.root_text())
                }),
        };
        weft_sema::Options {
            library: flags.library.unwrap_or(own.library),
            no_runtime: flags.no_runtime.unwrap_or(own.no_runtime),
            ..own
        }
    }

    /// W0804: a word in a file marker that is not a marker. A package takes
    /// its options from the manifest, so only a single file is checked.
    pub fn marker_diags(&self) -> Vec<Diagnostic> {
        let Some(f) = self
            .files
            .get(ROOT_UNIT)
            .filter(|_| self.manifest.is_none())
        else {
            return Vec::new();
        };
        weft_sema::marker_words(f.root_text())
            .into_iter()
            .filter(|(_, w)| !weft_sema::MARKERS.contains(w))
            .map(|(at, w)| {
                let lo = u32::try_from(at).unwrap_or(u32::MAX);
                let hi = u32::try_from(at + w.len()).unwrap_or(u32::MAX);
                let mut d = Diagnostic::warning(
                    Code::W0804,
                    format!("unknown file marker `{w}`; it has no effect"),
                    Span::new(lo, hi),
                )
                .note(format!(
                    "the markers are `{}`",
                    weft_sema::MARKERS.join("`, `")
                ));
                d.unit = ROOT_UNIT;
                d
            })
            .collect()
    }
}

/// A source file that does not load: W0001 when a file does not parse, or
/// W0903, W0904 or W0905 when a module file is not correct.
#[derive(Debug, thiserror::Error)]
#[error("{}", .diag.message)]
pub struct SyntaxError {
    /// The source of the unit, up to the file with the error.
    pub file: SourceFile,
    /// The diagnostic.
    pub diag: Diagnostic,
}

/// Reads the source file `path` of a unit, then each module file that it
/// names (`mod name`). The source of the unit holds all of these files
/// ([`SourceFile::push_part`]). The loader puts the items of each module file
/// into its `mod` item, so that the rest of the checker sees one tree, as for
/// `mod name { ... }`.
fn parse_unit(name: &str, path: &Path) -> Result<(SourceFile, Unit)> {
    let text =
        fs::read_to_string(path).with_context(|| format!("cannot read {}", path.display()))?;
    let mut ld = ModLoader {
        sf: SourceFile::new(path.display().to_string(), text.as_str()),
        ids: UnitIds::default(),
        seen: Vec::new(),
    };
    let mut file = ld.parse(&text, 0)?;
    if let Ok(c) = fs::canonicalize(path) {
        ld.seen.push((c, None));
    }
    // The root file is like `mod.wf`: its module files are next to it.
    let dir = path.parent().map_or_else(PathBuf::new, Path::to_path_buf);
    ld.load_items(&mut file.items, &dir)?;
    Ok((
        ld.sf,
        Unit {
            name: name.into(),
            file,
            is_std: false,
        },
    ))
}

/// The state of the module file loader of one unit.
struct ModLoader {
    /// The source of the unit, with each file read so far.
    sf: SourceFile,
    /// The next free ids of the unit.
    ids: UnitIds,
    /// Each file read so far, and the name of the `mod` that read it.
    seen: Vec<(PathBuf, Option<Span>)>,
}

impl ModLoader {
    /// Parses one file of the unit at offset `base`.
    fn parse(&mut self, text: &str, base: u32) -> Result<weft_syntax::ast::File> {
        parse_file_in(text, base, &mut self.ids).map_err(|e| {
            SyntaxError {
                file: self.sf.clone(),
                diag: Diagnostic::error(Code::W0001, e.message, e.span),
            }
            .into()
        })
    }

    /// Returns a load error with diagnostic `diag`.
    fn fail(&self, diag: Diagnostic) -> anyhow::Error {
        SyntaxError {
            file: self.sf.clone(),
            diag,
        }
        .into()
    }

    /// Loads the module files of `items`. `dir` is the directory of the
    /// module files of the module that holds `items`.
    fn load_items(&mut self, items: &mut [Item], dir: &Path) -> Result<()> {
        for it in items {
            let ItemKind::Mod(md) = &mut it.kind else {
                continue;
            };
            let sub = dir.join(&md.name.name);
            if md.origin == ModOrigin::File {
                let path = self.find(md, dir)?;
                let text = fs::read_to_string(&path)
                    .with_context(|| format!("cannot read {}", path.display()))?;
                let base = self.sf.push_part(path.display().to_string(), text.as_str());
                md.items = self.parse(&text, base)?.items;
                md.origin = ModOrigin::Loaded;
            }
            // `name.wf` and `name/mod.wf` both keep their module files in
            // `name/`. So does `mod name { ... }`.
            self.load_items(&mut md.items, &sub)?;
        }
        Ok(())
    }

    /// Returns the file of `mod name` in directory `dir`: `name.wf` or
    /// `name/mod.wf`. Records it, so that no other `mod` can load it.
    fn find(&mut self, md: &ModDecl, dir: &Path) -> Result<PathBuf> {
        let name = &md.name.name;
        let flat = dir.join(format!("{name}.wf"));
        let nested = dir.join(name).join("mod.wf");
        let path = match (flat.is_file(), nested.is_file()) {
            (true, false) => flat,
            (false, true) => nested,
            (true, true) => {
                return Err(self.fail(
                    Diagnostic::error(
                        Code::W0904,
                        format!(
                            "module `{name}` has two files: {} and {}",
                            flat.display(),
                            nested.display()
                        ),
                        md.name.span,
                    )
                    .note("keep one of the two files"),
                ));
            }
            (false, false) => {
                return Err(self.fail(
                    Diagnostic::error(
                        Code::W0903,
                        format!("module `{name}` has no file"),
                        md.name.span,
                    )
                    .note(format!(
                        "make {} or {}, or write `mod {name} {{ ... }}`",
                        flat.display(),
                        nested.display()
                    )),
                ));
            }
        };
        let canon = fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
        if let Some((_, by)) = self.seen.iter().find(|(p, _)| *p == canon) {
            let mut d = Diagnostic::error(
                Code::W0905,
                format!(
                    "module `{name}` loads {}, but that file is already a module",
                    path.display()
                ),
                md.name.span,
            );
            d = match by {
                Some(s) => d.note_at("the other `mod` that loads it", *s),
                None => d.note("it is the root file"),
            };
            return Err(self.fail(d));
        }
        self.seen.push((canon, Some(md.name.span)));
        Ok(path)
    }
}

/// Loads a file, or a package directory with `weft.toml`.
pub fn load(path: &Path) -> Result<Package> {
    if !path.exists() {
        bail!("cannot read {}: no such file or directory", path.display());
    }
    let prelude = weft_sema::prelude_unit()?;
    let mut files = vec![SourceFile::new("prelude.wf", weft_sema::PRELUDE_SRC)];
    let mut units = vec![prelude];
    if path.is_file() {
        let (sf, u) = parse_unit("", path)?;
        files.push(sf);
        units.push(u);
        return Ok(Package {
            files,
            units,
            manifest: None,
            deps: Vec::new(),
        });
    }
    let manifest = Manifest::read(&path.join("weft.toml"))?;
    let root_file = root_source(path, manifest.package.kind)?;
    let (sf, u) = parse_unit("", &root_file)?;
    files.push(sf);
    units.push(u);
    let mut deps = Vec::new();
    for (name, d) in &manifest.dependencies {
        let dir: PathBuf = path.join(&d.path);
        let dm_path = dir.join("weft.toml");
        let dm = if dm_path.exists() {
            Some(Manifest::read(&dm_path)?)
        } else {
            None
        };
        let src = root_source(&dir, Kind::Lib)?;
        let (sf, u) = parse_unit(name, &src)?;
        let mut authority = BTreeSet::new();
        let mut foreign = false;
        for a in &d.authority {
            let word = a.to_ascii_lowercase();
            if word == FOREIGN {
                foreign = true;
                continue;
            }
            // The other words name standard effects: `net`, `log`, `io`, ...
            let canon = effects::std_alias(&word)
                .with_context(|| format!("unknown effect `{a}` in the authority of `{name}`"))?;
            authority.extend(canon);
        }
        let authority = effects::close(&authority);
        deps.push(Dependency {
            name: name.clone(),
            unit: units.len(),
            authority,
            foreign,
            written: d.authority.clone(),
            manifest: dm,
        });
        files.push(sf);
        units.push(u);
    }
    Ok(Package {
        files,
        units,
        manifest: Some(manifest),
        deps,
    })
}

fn root_source(dir: &Path, kind: Kind) -> Result<PathBuf> {
    let main = dir.join("src/main.wf");
    let lib = dir.join("src/lib.wf");
    let pick = match kind {
        Kind::Bin if main.is_file() => main,
        _ if lib.is_file() => lib,
        _ if main.is_file() => main,
        _ => bail!("{} has no src/main.wf or src/lib.wf", dir.display()),
    };
    Ok(pick)
}

/// W0901 and W0902: dependency authority and the GC switch.
pub fn package_diags(pkg: &Package, a: &Analysis) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    if let Some(m) = &pkg.manifest {
        if m.package.gc && m.package.kind == Kind::Lib {
            let mut d = Diagnostic::error(
                Code::W0902,
                "a library cannot enable the GC tier; only a binary may",
                Span::default(),
            )
            .note("weft.toml sets `gc = true` in [package]");
            d.unit = ROOT_UNIT;
            out.push(d);
        }
    }
    for dep in &pkg.deps {
        if dep.manifest.as_ref().is_some_and(|m| m.package.gc) {
            let mut d = Diagnostic::error(
                Code::W0902,
                format!(
                    "dependency `{}` enables the GC tier; libraries may never require it",
                    dep.name
                ),
                Span::default(),
            );
            d.unit = dep.unit;
            out.push(d);
        }
        for (i, f) in a.program.fn_ids().zip(&a.program.fns) {
            // Each function of the dependency counts, also a private one: a public
            // function or a returned closure can run it. A function needs what it
            // states and what its body does, with the closures that the body makes
            // and returns, also a closure that the body does not call.
            if a.program.mods[f.module].unit != dep.unit {
                continue;
            }
            if f.decl.is_extern && !dep.foreign {
                let mut d = Diagnostic::error(
                    Code::W0901,
                    format!(
                        "dependency `{0}` declares the foreign function `{1}`, but the project does not grant `{FOREIGN}` to `{0}`",
                        dep.name, f.path
                    ),
                    f.decl.name.span,
                )
                .note("nothing can check what foreign code does, also not the effects that it states")
                .note(format!(
                    "add `{FOREIGN}` to `authority` of [dependencies.{}] in weft.toml only if you trust this code with everything",
                    dep.name
                ));
                d.unit = dep.unit;
                out.push(d);
            }
            // The other grants name standard effects only. A user effect of the
            // dependency needs a handler of the caller, not authority. The facts
            // name a user effect by its identity (`dep.Log`), so a user effect with
            // the name of a standard effect does not count either.
            let mut performs = a.sigs[i].effects.named.clone();
            for b in a.bodies.iter().filter(|b| b.func == Some(i)) {
                performs.extend(b.effects.named.iter().cloned());
                performs.extend(b.facts.escapes_at.iter().map(|(_, e)| e.clone()));
            }
            performs.retain(|e| effects::is_std(e));
            let needs: BTreeSet<String> = effects::close(&performs);
            let extra: Vec<&String> = needs
                .iter()
                .filter(|e| !dep.authority.contains(*e))
                .collect();
            if extra.is_empty() {
                continue;
            }
            let wanted: Vec<String> = extra.iter().map(|e| effects::in_signature(e)).collect();
            let mut d = Diagnostic::error(
                Code::W0901,
                format!(
                    "dependency `{}` function `{}` needs `{}`, but the project grants `{}` only [{}]",
                    dep.name,
                    f.path,
                    wanted.join(", "),
                    dep.name,
                    dep.written.join(", ")
                ),
                f.decl.name.span,
            )
            .note(format!("grant it in weft.toml: [dependencies.{}] authority = [\"{}\"]", dep.name, wanted.join("\", \"")));
            d.unit = dep.unit;
            out.push(d);
        }
    }
    out
}
