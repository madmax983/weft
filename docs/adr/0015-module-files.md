# ADR 0015: Module files

Status: accepted (decision of the user). Date: 2026-11-30.

## Context

Before this decision, each unit (the root of a program, or a dependency) was one file.
Only `mod name { ... }` made a module, so all the modules of a unit were in that one
file. A program could not put a module `logger` in `logger.wf`.

A span is two byte offsets (`Span { lo, hi }`) with no file. The diagnostics, the
interpreter and the gate find the source of a span through the unit of the item
(`Package::files[unit]`). Two files in one unit would then give the same offsets to
different text.

## Decision

1. **Syntax.** `mod name` with no braces declares a module whose items are in a file.
   A semicolon after the name is allowed (`mod name;`), as in Rust. `pub mod name` is
   allowed. The grammar is:

   ```text
   mod = "mod" NAME ( "{" item* "}" | ";"? )
   ```

2. **Which file.** The rule is the Rust rule (`mod.rs` style and the newer style). Each
   module has a directory for its module files:

   | Module | Its file | The directory of its module files |
   | --- | --- | --- |
   | the root (`src/main.wf`, `src/lib.wf`, or the file that `weft check` gets) | itself | the directory of the file |
   | `mod name` in a module with directory `D` | `D/name.wf` or `D/name/mod.wf` | `D/name/` |
   | `mod name { ... }` in a module with directory `D` | (the file of the parent) | `D/name/` |

   So `main.wf` with `mod logger` loads `logger.wf` or `logger/mod.wf`. A `mod format`
   in either of those files loads `logger/format.wf` or `logger/format/mod.wf`.

3. **Errors.** These stop the load, as a syntax error does:
   - W0903: neither file exists.
   - W0904: both files exist.
   - W0905: the file is already a module of the unit, or it is the root file. Because
     each module file is in a deeper directory than its parent, this can occur only
     through a symbolic link. A link back to a parent directory makes a cycle, and
     W0905 stops it at the first file that is read again.

   A source text that no loader reads (for example `weft_check::check_source`) cannot
   load a module file, so analysis gives W0903 at each `mod name`.

4. **One tree.** The loader (`weft-cli/src/package.rs`, `ModLoader`) parses each module
   file and puts its items into the `mod` item, and sets `ModDecl::origin` to
   `ModOrigin::Loaded`. Name resolution, `pub`, the facts, the checker, the core IR and
   the interpreter see the same tree as for `mod name { ... }`. They do not change.

5. **One offset space for each unit (a source map).** The source of a unit
   (`SourceFile`) holds the text of each of its files, one after the other, with a line
   break between two files (`SourceFile::push_part`). The parser parses each file at the
   offset of its first byte (`parse_file_in`), and continues the expression and pattern
   ids of the unit (`UnitIds`). So each span is unique in its unit, and the offset tells
   the file. `SourceFile::name_at`, `line_col` and `line` give the file name and the
   line in that file. A note in another file than its diagnostic shows `file:line`
   (`SourceFile::line_ref`). This is the source map of `rustc`.

6. **File markers.** Only the root file has marker lines (`// weft: library`). A marker
   line in a module file has no effect (`SourceFile::root_text`).

## Alternatives

- **A file id in `Span`.** Each span would get a field with its file. That changes each
  `Span` value in each crate, the facts and the IR spans, and it conflicts with the
  work on the IR that goes on at the same time. The offset space gives the same result:
  the offset tells the file. It changes only the source map and the loader.
- **Splice the text.** Paste the text of each module file into the braces of its `mod`
  item and parse one text. The line numbers in the diagnostics would then be wrong.

## Consequences

- Visibility does not change: `pub` controls what another package can use (W0101). In
  one package, each module sees each item of each other module, also with module
  files. Rust has module privacy. Weft can add it later, with its own decision.
- The digests of the gate (`weft-gate`) name a body by the root file of its unit, as
  before. The diagnostics and the gate records name the file that holds the span.
- The pretty-printer prints `mod name` for a module file that is not
  loaded, and the items in braces for a loaded one.

## Tests

`crates/weft-cli/tests/modules.rs` (the loader, the locations of diagnostics and of run
errors, W0903 to W0905, packages and dependencies), `crates/weft-syntax/tests/parser.rs`
(the syntax, the shared id and offset space), `crates/weft-syntax/src/source.rs` (the
source map), `props.rs` (the pretty-printer round trip), and
`tests/programs/96_module_files.wf` (W0903 with no loader).
